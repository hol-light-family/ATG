(* ========================================================================= *)
(* The vocabulary of the degree bounds over a family of local models: the    *)
(* rate condition on zoom and metric exponent, the flattened index           *)
(* ultrafilter, the price of a fresh single input with powers at the lines   *)
(* (beal_deg_one_cost), exposure of the scores, legs on all inputs jointly,  *)
(* the multi-input price (beal_deg_multi_cost), the scaled lifts and the     *)
(* plain legs, monomial bonus, the Segre count.                              *)
(* The two laws that are stated in this vocabulary stand in files of their   *)
(* own,                                                                      *)
(*   Beal/beal_degree_segre.ml     BEAL_DEG_SEGRE_THEORY_BOUND               *)
(*   Beal/beal_degree_penalty.ml   BEAL_DEG_PENALTY_THEORY_BOUND             *)
(* and a file that uses a law needs its file. None of the four files         *)
(* Beal/beal_degree_degree_bound.ml, Beal/beal_degree_power_body.ml,         *)
(* Beal/beal_degree_span.ml, Beal/beal_degree_tensor.ml uses one of the two  *)
(* laws.                                                                     *)
(*                                                                           *)
(*   beal_deg_rate p u L b                 the rate condition                *)
(*   beal_deg_flat u : (W#(B)beal_lm_iota)net   the flattened ultrafilter    *)
(*   beal_deg_one_cost L b J S d h s       the price of a single input       *)
(*   beal_deg_exposed u L b J S d h s a    exposure of the scores            *)
(*   beal_deg_legs L J I' M                M is a family of legs on all      *)
(*                                         inputs (typing predicate)         *)
(*   beal_deg_multi_cost L J I' S d h M    the multi-input price             *)
(*   beal_deg_val_at L b I' s z j i        the scaled lifts                  *)
(*   beal_deg_plain L b I' s               the plain legs                    *)
(*   beal_deg_bonus u L b J I' s M g       the monomial bonus                *)
(*   beal_deg_segre_count K k              the Segre count                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index type of the family is the type variable W; the ultrafilter is *)
(*   u:(W)net with lib_ultrafilter u; the family of local models is          *)
(*   L:W->beal_lm with !w. beal_lm_local_model p (L w) (the prime p is an    *)
(*   argument of beal_deg_rate, as of beal_lm_local_model); b is b:W->real.  *)
(*   The typing is NOT part of the predicates below: the statements carry    *)
(*   it.                                                                     *)
(* - beal_deg_flat u is the tensor of u and beal_lm_u: beal_asym_tensor u    *)
(*   beal_lm_u (beal_asym_tensor of Beal/beal_asymptotic_iteration.ml), on   *)
(*   the index type W#(B)beal_lm_iota. BEAL_DEG_EVENTUALLY_FLAT unfolds      *)
(*   eventually along it.                                                    *)
(* - That b tends to infinity along u is lib_tendsto b u at_posinfinity (the *)
(*   form of BEAL_SM_TENDSTO_B; BEAL_COUNTABLE_TENDSTO_POSINFINITY unfolds   *)
(*   it); the logarithm is lib_rlog (on a local model its argument, the      *)
(*   absolute value of p, is positive: BEAL_LM_AV_P_POS, LIB_RLOG_POS); the  *)
(*   absolute value of p in L w is beal_cone_pm_av (beal_lm_pm (L w))        *)
(*   (ring_of_num (beal_cone_pm_ring (beal_lm_pm (L w))) p).                 *)
(* - The index set of the lines is a set J:U->bool of ANY type U, with       *)
(*   FINITE J in the statements; the sites h:U->real^2 and s, a:U->real are  *)
(*   constrained on J only. The index set of the inputs is a finite set      *)
(*   I':idx->bool of idx (I is a HOL constant), because it is the index set  *)
(*   of beal_cone_env_pi and of the codes ixpi; the sectors are              *)
(*   S:idx->beal_sector, and the scores of all inputs are s:idx->U->real.    *)
(*   The index sets J and I' are arguments of beal_deg_one_cost, _exposed,   *)
(*   _legs, _multi_cost, _bonus, after L and b.                              *)
(* - The assignment set of a single input is                                 *)
(*   ring_carrier (beal_lm_r (L (FST z)) (SND z)); the assignment set of all *)
(*   inputs is the set of codes                                              *)
(*   ixpi I' (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z))), with the    *)
(*   coordinates ixapp I' x i. The price model is beal_lm_pm (L (FST z)).    *)
(* - beal_deg_one_cost and beal_deg_multi_cost are asymptotic quantities for *)
(*   beal_deg_flat u: they are REPRESENTATIVES W#(B)beal_lm_iota->real       *)
(*   (Beal/beal_asymptotic.ml); the ultrafilter is not an argument. An       *)
(*   equation or inequality between them is beal_asym_eq (beal_deg_flat u)   *)
(*   or beal_asym_le (beal_deg_flat u); a constant c is \z. c; sums and      *)
(*   differences are taken at the indices.                                   *)
(* - The floor tap is beal_cone_body_tap .. d (\x:idx. x); the sums of       *)
(*   bodies and of legs are beal_cone_body_sum, beal_cone_leg_sum over J and *)
(*   I'; scalar multiples and the product over i of the powers of            *)
(*   beal_deg_val_at are written out pointwise (ring_mul, ring_product,      *)
(*   ring_pow), as in Beal/beal_degree_power.ml.                             *)
(* - beal_deg_exposed. The scores s with t added at j are                    *)
(*   \i. s i + (if i = j then t else &0) (the term of                        *)
(*   Beal/beal_segre_roof.ml); the derivative is                             *)
(*   (f has_real_derivative --(a j)) (atreal (&0)); for all t near 0 is      *)
(*   ?e. &0 < e /\ !t. abs t < e ==> .. (the FULL neighbourhood of 0, the    *)
(*   point t = 0 included; the net atreal (&0) is punctured and would be a   *)
(*   weaker hypothesis).                                                     *)
(* - A family of legs is M:W#(B)beal_lm_iota->U->(idx->B)->bool (a leg over  *)
(*   the field B, written out because the abbreviation beal_leg is over A)   *)
(*   with the typing predicate beal_deg_legs L J I' M: M z j is a leg on the *)
(*   multi-input assignment set for every z and every j IN J.                *)
(* - beal_deg_bonus. The exponents are k:idx->num and g is                   *)
(*   g:W->U->(idx->num)->real; neither is normalized. The definition         *)
(*   quantifies over ALL k:idx->num; the monomial depends on k through its   *)
(*   values on I' only. For a g that depends on k through its values on I'   *)
(*   only (e.g. the bonus of BEAL_DEG_SEGRE_THEORY_BOUND) this is the        *)
(*   condition for the exponents on I'. A statement that quantifies over g   *)
(*   should have that hypothesis on g.                                       *)
(* - beal_deg_segre_count. k is k:idx->num on the index set                  *)
(*   ixprod (ixnums 2) (ixnums K) (pairs of a truth value and a number below *)
(*   K, false = Ixn 0, true = Ixn 1): the pair (false,i) is                  *)
(*   ixpair (Ixn 0) (Ixn i). The subtraction is the truncated one of the     *)
(*   natural numbers; K is an explicit argument.                             *)
(*                                                                           *)
(* Theorems.                                                                 *)
(* - BEAL_DEG_RATE_POS (the zoom of a rate is eventually positive).          *)
(* - BEAL_DEG_FLAT_ULTRAFILTER (beal_deg_flat u is an ultrafilter),          *)
(*   _EVENTUALLY_FLAT.                                                       *)
(* - BEAL_DEG_INPUTS_FINITE: the multi-input assignment set is finite and    *)
(*   nonempty; BEAL_DEG_PLAIN (beal_deg_plain is a family of legs).          *)
(* Inputs: Beal/beal_degree_power.ml (beal_cone_pm_scl, beal_cone_leg_power, *)
(* beal_cone_leg_sum); Beal/beal_local_model.ml (beal_lm, the stage rings,   *)
(* beal_lm_lift, beal_lm_u); Beal/beal_cone_price.ml (beal_cone_body_cost;   *)
(* through it beal_cone_body_tap, beal_cone_leg_at_site, environments);      *)
(* Beal/beal_asymptotic.ml and Beal/beal_asymptotic_iteration.ml             *)
(* (beal_asym_le, _eq, _tensor); Beal/beal_lib_wc.ml (weak compositions:     *)
(* used by the hypothesis of BEAL_DEG_PENALTY_THEORY_BOUND only, that is by  *)
(* Beal/beal_degree_penalty.ml).                                             *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_degree_power.ml";;
needs "Beal/beal_local_model.ml";;
needs "Beal/beal_cone_price.ml";;
needs "Beal/beal_asymptotic.ml";;
needs "Beal/beal_asymptotic_iteration.ml";;
needs "Beal/beal_lib_wc.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rate condition and the flattened ultrafilter.                         *)
(* ------------------------------------------------------------------------- *)

(* The rate condition: bounds needed on zoom and metric exponent *)
let beal_deg_rate = new_definition
 `beal_deg_rate (p:num) (u:(W)net) (L:W->beal_lm) (b:W->real) <=>
    lib_tendsto b u at_posinfinity /\
    ?C. eventually
          (\w. b w *
               --lib_rlog(beal_cone_pm_av (beal_lm_pm (L w))
                            (ring_of_num (beal_cone_pm_ring (beal_lm_pm (L w)))
                                         p)) <= C) u`;;

(* The zoom of a rate is eventually positive                                 *)
let BEAL_DEG_RATE_POS = prove
 (`!p (u:(W)net) (L:W->beal_lm) b.
        beal_deg_rate p u L b ==> eventually (\w. &0 < b w) u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_deg_rate]) THEN
  REWRITE_TAC[lib_tendsto] THEN
  DISCH_THEN(MP_TAC o SPEC `\x:real. &0 < x`) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `&1` THEN REAL_ARITH_TAC);;

(* The flattened index ultrafilter *)
let beal_deg_flat = new_definition
 `(beal_deg_flat:(W)net->(W#(B)beal_lm_iota)net) u =
    beal_asym_tensor u beal_lm_u`;;

(* It is an ultrafilter *)
let BEAL_DEG_FLAT_ULTRAFILTER = prove
 (`!u:(W)net.
        lib_ultrafilter u
        ==> lib_ultrafilter (beal_deg_flat u:(W#(B)beal_lm_iota)net)`,
  SIMP_TAC[beal_deg_flat; BEAL_ASYM_TENSOR_ULTRAFILTER; BEAL_LM_U]);;

(* Eventually along beal_deg_flat u, unfolded *)
let BEAL_DEG_EVENTUALLY_FLAT = prove
 (`!(u:(W)net) (q:W#(B)beal_lm_iota->bool).
        eventually q (beal_deg_flat u) <=>
        eventually (\w. eventually (\i. q (w,i)) beal_lm_u) u`,
  REWRITE_TAC[beal_deg_flat; BEAL_ASYM_EVENTUALLY_TENSOR]);;

(* ------------------------------------------------------------------------- *)
(* Single inputs: the price and its exposure.                                *)
(* ------------------------------------------------------------------------- *)

(* The price of a fresh single input with powers at the lines j, scores s j  *)
(* before division by zoom; includes the floor tap. A representative of an   *)
(* asymptotic quantity for beal_deg_flat u                                   *)
let beal_deg_one_cost = new_definition
 `beal_deg_one_cost (L:W->beal_lm) (b:W->real) (J:U->bool) (S:beal_sector)
                    (d:real^2) (h:U->real^2) (s:U->real) =
    \z:W#(B)beal_lm_iota.
      beal_cone_body_cost (beal_lm_pm (L (FST z)))
        (ring_carrier (beal_lm_r (L (FST z)) (SND z)))
        (beal_cone_body_add (beal_lm_pm (L (FST z)))
           (ring_carrier (beal_lm_r (L (FST z)) (SND z)))
           (beal_cone_body_tap (beal_lm_pm (L (FST z)))
              (ring_carrier (beal_lm_r (L (FST z)) (SND z))) d (\x:idx. x))
           (beal_cone_body_sum (beal_lm_pm (L (FST z)))
              (ring_carrier (beal_lm_r (L (FST z)) (SND z))) J
              (\j. beal_cone_leg_at_site (beal_lm_pm (L (FST z)))
                     (ring_carrier (beal_lm_r (L (FST z)) (SND z)))
                     (beal_cone_leg_power (beal_lm_pm (L (FST z)))
                        (ring_carrier (beal_lm_r (L (FST z)) (SND z)))
                        (\x. ring_mul
                               (beal_cone_pm_ring (beal_lm_pm (L (FST z))))
                               (beal_cone_pm_scl (beal_lm_pm (L (FST z)))
                                                 (s j / b (FST z)))
                               (beal_lm_lift (L (FST z)) (SND z) x)))
                     (h j))))
        (beal_cone_env_atom S (ring_carrier (beal_lm_r (L (FST z)) (SND z))))`;;

(* Exposure: the single-input price is differentiable in each score, with    *)
(* derivative -a j                                                           *)
let beal_deg_exposed = new_definition
 `beal_deg_exposed (u:(W)net) (L:W->beal_lm) (b:W->real) (J:U->bool)
                   (S:beal_sector) (d:real^2) (h:U->real^2)
                   (s:U->real) (a:U->real) <=>
    !j. j IN J
        ==> ?f. (f has_real_derivative --(a j)) (atreal (&0)) /\
                ?e. &0 < e /\
                    !t. abs t < e
                        ==> beal_asym_eq (beal_deg_flat u)
                              (\z:W#(B)beal_lm_iota.
                                 beal_deg_one_cost L b J S d h
                                   (\i. s i + (if i = j then t else &0)) z -
                                 beal_deg_one_cost L b J S d h s z)
                              (\z. f t)`;;

(* ------------------------------------------------------------------------- *)
(* All inputs jointly.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The typing predicate of a family M of legs on all inputs *)
let beal_deg_legs = new_definition
 `beal_deg_legs (L:W->beal_lm) (J:U->bool) (I':idx->bool)
                (M:W#(B)beal_lm_iota->U->(idx->B)->bool) <=>
    !z j. j IN J
          ==> beal_cone_leg (beal_lm_pm (L (FST z)))
                (ixpi I' (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                (M z j)`;;

(* The multi-input assignment set is finite and nonempty                     *)
let BEAL_DEG_INPUTS_FINITE = prove
 (`!p (Lm:beal_lm) i (I':idx->bool).
        beal_lm_local_model p Lm /\ FINITE I'
        ==> FINITE (ixpi I' (\k:idx. ring_carrier (beal_lm_r Lm i))) /\
            ~(ixpi I' (\k:idx. ring_carrier (beal_lm_r Lm i)) = {})`,
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPI; BEAL_LM_FINITE; TR_BASIC_IXPI_EQ_EMPTY;
    RING_CARRIER_NONEMPTY]);;

(* The multi-input price: the price of the legs M at the lines, with the     *)
(* floor tap, in the environment of the inputs. A representative             *)
let beal_deg_multi_cost = new_definition
 `beal_deg_multi_cost (L:W->beal_lm) (J:U->bool) (I':idx->bool)
                      (S:idx->beal_sector) (d:real^2) (h:U->real^2)
                      (M:W#(B)beal_lm_iota->U->(idx->B)->bool) =
    \z. beal_cone_body_cost (beal_lm_pm (L (FST z)))
          (ixpi I' (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
          (beal_cone_body_add (beal_lm_pm (L (FST z)))
             (ixpi I' (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
             (beal_cone_body_tap (beal_lm_pm (L (FST z)))
                (ixpi I' (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                d (\x:idx. x))
             (beal_cone_body_sum (beal_lm_pm (L (FST z)))
                (ixpi I' (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z)))) J
                (\j. beal_cone_leg_at_site (beal_lm_pm (L (FST z)))
                       (ixpi I'
                          (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                       (M z j) (h j))))
          (beal_cone_env_pi I'
             (\i. beal_cone_env_atom (S i)
                    (ring_carrier (beal_lm_r (L (FST z)) (SND z)))))`;;

(* The scaled lifts on the multi-input environment *)
let beal_deg_val_at = new_definition
 `beal_deg_val_at (L:W->beal_lm) (b:W->real) (I':idx->bool) (s:idx->U->real)
                  (z:W#(B)beal_lm_iota) (j:U) (i:idx) =
    \x:idx. ring_mul (beal_cone_pm_ring (beal_lm_pm (L (FST z))))
              (beal_cone_pm_scl (beal_lm_pm (L (FST z))) (s i j / b (FST z)))
              (beal_lm_lift (L (FST z)) (SND z) (ixapp I' x i))`;;

(* The plain legs: the sum over the inputs of the power legs of the scaled   *)
(* lifts                                                                     *)
let beal_deg_plain = new_definition
 `beal_deg_plain (L:W->beal_lm) (b:W->real) (I':idx->bool) (s:idx->U->real) =
    \(z:W#(B)beal_lm_iota) (j:U).
       beal_cone_leg_sum (beal_lm_pm (L (FST z)))
         (ixpi I' (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z)))) I'
         (\i. beal_cone_leg_power (beal_lm_pm (L (FST z)))
                (ixpi I' (\i. ring_carrier (beal_lm_r (L (FST z)) (SND z))))
                (beal_deg_val_at L b I' s z j i))`;;

(* beal_deg_plain is a family of legs *)
let BEAL_DEG_PLAIN = prove
 (`!p (L:W->beal_lm) b (J:U->bool) (I':idx->bool) s.
        (!w. beal_lm_local_model p (L w)) /\ FINITE I'
        ==> beal_deg_legs L J I' (beal_deg_plain L b I' s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_deg_legs; beal_deg_plain] THEN
  ASM_SMT_TAC[BEAL_LM_PM; BEAL_CONE_LEG_SUM; BEAL_CONE_LEG_POWER;
    BEAL_DEG_INPUTS_FINITE]);;

(* The bonus: monomial membership; prices gain g (so valuations lose g) on   *)
(* top of the ordinary input scores                                          *)
let beal_deg_bonus = new_definition
 `beal_deg_bonus (u:(W)net) (L:W->beal_lm) (b:W->real) (J:U->bool)
                 (I':idx->bool) (s:idx->U->real)
                 (M:W#(B)beal_lm_iota->U->(idx->B)->bool)
                 (g:W->U->(idx->num)->real) <=>
    eventually
      (\z. !j k. j IN J
                 ==> (\x. ring_mul (beal_cone_pm_ring (beal_lm_pm (L (FST z))))
                            (beal_cone_pm_scl (beal_lm_pm (L (FST z)))
                                              (--(g (FST z) j k)))
                            (ring_product
                               (beal_cone_pm_ring (beal_lm_pm (L (FST z)))) I'
                               (\i. ring_pow
                                      (beal_cone_pm_ring
                                         (beal_lm_pm (L (FST z))))
                                      (beal_deg_val_at L b I' s z j i x)
                                      (k i)))) IN M z j)
      (beal_deg_flat u)`;;

(* ------------------------------------------------------------------------- *)
(* The Segre count.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The extractable degree for the Segre bonus; k is a function on the index  *)
(* set ixprod (ixnums 2) (ixnums K)                                          *)
let beal_deg_segre_count = new_definition
 `beal_deg_segre_count (K:num) (k:idx->num) =
    MIN (nsum {i | i < K} (\i. k (ixpair (Ixn 0) (Ixn i))) - K)
        (nsum {i | i < K} (\i. k (ixpair (Ixn 1) (Ixn i))))`;;

type_invention_error := false;;
