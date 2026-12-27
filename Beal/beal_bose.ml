(* ========================================================================= *)
(* The bounds for the common seed, the Bose distributions, the radial Bose   *)
(* measure of a local model, and the laws on one local model.                *)
(*                                                                           *)
(*   beal_bose_seed_bit_fee q, beal_bose_seed_loss p h b s                   *)
(*                              the bounds for the seed                      *)
(*   beal_bose_cdf ff           the distribution function, real->real        *)
(*   beal_stieltjes_measure (beal_bose_cdf ff)                               *)
(*                              its measure (a density)                      *)
(*   beal_bose_zoom ff b        the zoom of that measure (a density)         *)
(*   beal_lm_mu Lm si           the Bose measure, real->real->real           *)
(*   beal_lm_query_laws p Lm    the query laws on one model                  *)
(*   beal_lm_bose_laws p Lm, beal_lm_bose_laws_ask_seed (:A) p Lm            *)
(*                              the Bose laws on one model                   *)
(*   BEAL_LM_QUERY_LAWS_..., BEAL_LM_BOSE_LAWS_...                           *)
(*                              the projections                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Seed: the logarithm of beal_bose_seed_bit_fee is lib_rlog (the fee is 0 *)
(*   at q = 0); p is a natural number; beal_bose_seed_q and                  *)
(*   beal_bose_seed_cutoff are those of Beal/beal_bose_seed_basic.ml.        *)
(* - Measures are densities. beal_bose_cdf ff is the function x |-> the      *)
(*   right limit at x of the derivative of ff when that derivative is        *)
(*   monotone, the constant 0 otherwise: the derivative (0 where there is    *)
(*   none) is beal_stieltjes_deriv, and the right limit of a monotone        *)
(*   function at x is the infimum of its values on {y | x < y}. Its measure  *)
(*   is the density beal_stieltjes_measure (beal_bose_cdf ff) of the support *)
(*   file Beal/beal_bose_support_stieltjes.ml: the density of the Stieltjes  *)
(*   measure when there is one, the zero function otherwise.                 *)
(* - beal_bose_zoom ff b is the image of that measure under x |-> b / x for  *)
(*   0 < b, the zero measure otherwise. With rho the density of the measure  *)
(*   of beal_bose_cdf ff the density of the image at r is                    *)
(*   rho (b / r) * b / r pow 2 (for r < 0 too). So beal_bose_zoom ff b is a  *)
(*   measure for EVERY ff and b (BEAL_BOSE_ZOOM_MEAS). Where the Stieltjes   *)
(*   measure has no density (the derivative of ff monotone with a jump or a  *)
(*   singular part) it is the zero function. The function variable is ff (F  *)
(*   is a constant of HOL).                                                  *)
(* - beal_lm_mu Lm si b is the zoom of h |-> beal_lm_pot Lm si h (&1), a     *)
(*   density. Equality of these measures is beal_meas_eq, the order          *)
(*   beal_meas_le, a sum the pointwise sum, the image under r |-> t * r      *)
(*   beal_meas_map_mul t, finiteness on a half line                          *)
(*   beal_meas_finite .. {x | r <= x}, integrability and the integral of f   *)
(*   beal_meas_integrable_on .. (:real) f, beal_meas_integral_on .. (:real)  *)
(*   f (Beal/beal_lib_meas.ml); the logarithmic measure is                   *)
(*   beal_prof_log_haar (Beal/beal_profile_log_haar.ml).                     *)
(* - The laws. beal_lm_query_laws p Lm is a conjunction of 16 laws and       *)
(*   beal_lm_bose_laws p Lm of beal_lm_query_laws p Lm and 8 more, with a    *)
(*   projection theorem for most conjuncts (proved by unfolding). The typing *)
(*   hypothesis beal_lm_local_model p Lm is NOT a conjunct: it is the        *)
(*   hypothesis of the law BEAL_BOSE_LAWS. In the laws:                      *)
(*   . the series is beal_lm_series Lm; an equation or inequality between    *)
(*     asymptotic quantities (cap, cost) is beal_asym_eq beal_lm_u,          *)
(*     beal_asym_le beal_lm_u between representatives, a constant c is       *)
(*     \i. c, a finite sum the pointwise sum;                                *)
(*   . the family of groups of beal_lm_query Lm si S .. is                   *)
(*     \i. beal_prof_shape_xgroup S (beal_lm_r Lm i), that of                *)
(*     beal_lm_ask Lm si .. is \i. ring_additive_group (beal_lm_r Lm i)      *)
(*     (Beal/beal_bose_query.ml); an equation between probes is HOL equality *)
(*     (both sides are normalized probes when Lm is a local model), the      *)
(*     order of probes is beal_pc_probe_le, the sup beal_pc_probe_sup;       *)
(*   . the scaling of a shape and the maps of a unary and of a bilinear map  *)
(*     on the carriers are beal_prof_shape_xscale, _unary_xf, _bilin_xf; the *)
(*     coordinate d of x is beal_prof_shape_vec S (beal_lm_r Lm i) x d for d *)
(*     below the dimension; the second and third shapes are S', S'';         *)
(*     beal_prof_shape_unary_reflects (:B) .. is at the type B of the arena; *)
(*   . the eleventh query law (the coordinates of a query): the left side is *)
(*     a normalized probe and the right side is vacuous for a shape of       *)
(*     dimension 0, so the hypotheses beal_pc_world (beal_lm_series Lm) W    *)
(*     and the typing of x are explicit;                                     *)
(*   . a family of environments is A with beal_pc_envs A;                    *)
(*     x:(B)beal_lm_iota->idx->B is without typing (the hypothesis gives     *)
(*     x i z IN beal_lm_s Lm i eventually; the power leg of an observation   *)
(*     that is not integral is the zero leg, so the family of bodies is      *)
(*     typed at every i); u is in ring_carrier of the field; Y is a finite   *)
(*     set Y:idx->bool; x i y is in ring_carrier (beal_lm_r Lm i) at EVERY   *)
(*     i, f i maps the carrier of A i into Y at every i (the maps of a       *)
(*     reading are typed at all indices).                                    *)
(* - The seed law quantifies over all fields k (algebraically closed, of     *)
(*   characteristic 0) with a ring homomorphism into the arena. A HOL        *)
(*   definition cannot quantify over types, so this law is a predicate of    *)
(*   its own with a phantom type argument: beal_lm_bose_laws_ask_seed (:A) p *)
(*   Lm, about the fields k:A ring. The Bose laws of a model are             *)
(*   beal_lm_bose_laws p Lm and beal_lm_bose_laws_ask_seed (:A) p Lm for     *)
(*   every type A.                                                           *)
(*                                                                           *)
(* THE BOSE LAWS THEMSELVES are theorems of Beal/beal_bose_existence.ml:     *)
(*   BEAL_BOSE_LAWS             !p (Lm:beal_lm). beal_lm_local_model p Lm    *)
(*                                  ==> beal_lm_bose_laws p Lm               *)
(*   BEAL_BOSE_LAWS_ASK_SEED    !p (Lm:beal_lm). beal_lm_local_model p Lm    *)
(*                                  ==> beal_lm_bose_laws_ask_seed (:A) p Lm *)
(*   BEAL_BOSE_TENDS_MU, BEAL_BOSE_TENDS_SEED_LOSS                           *)
(* HOW A FILE ABOVE USES THEM:                                               *)
(*  1. Its statements have the typing hypotheses only                        *)
(*     (beal_lm_local_model p Lm, or those of a scaled model); they never    *)
(*     have beal_lm_bose_laws p Lm as a hypothesis.                          *)
(*  2. In a proof a law is its projection BEAL_LM_BOSE_LAWS_... (for a query *)
(*     law: BEAL_LM_QUERY_LAWS_... after BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS;    *)
(*     for the seed law: BEAL_LM_BOSE_LAWS_ASK_SEED applied to               *)
(*     BEAL_BOSE_LAWS_ASK_SEED) applied to MATCH_MP BEAL_BOSE_LAWS of the    *)
(*     typing hypothesis.                                                    *)
(*  3. The file needs Beal/beal_bose.ml and Beal/beal_bose_existence.ml.     *)
(*  4. Some statements are proved through an auxiliary lemma                 *)
(*     (BEAL_SENS_MU_AE_POS_OF_LAWS, BEAL_SENS_INTEGRAL_READY_OF_LAWS of     *)
(*     Beal/beal_sensor_measure.ml) with the explicit hypothesis             *)
(*     beal_lm_bose_laws p Lm, from which the statement follows by MATCH_MP  *)
(*     with BEAL_BOSE_LAWS.                                                  *)
(* (The same holds for the universal Bose law BEAL_UNIV_BOSE_MU_EQ of        *)
(* Beal/beal_bose_existence.ml, see Beal/beal_bose_gauss.ml.)                *)
(*                                                                           *)
(* Inputs: Beal/beal_bose_query.ml, Beal/beal_bose_cost.ml,                  *)
(* Beal/beal_bose_seed_basic.ml, Beal/beal_profile_log_haar.ml,              *)
(* Beal/beal_probe_calculus_reading_laws.ml (no statement or proof of this   *)
(* file uses a law of the last), Beal/beal_bose_support_stieltjes.ml         *)
(* (Stieltjes measures; it loads Beal/beal_lib_meas.ml).                     *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 33 of the 40 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_query.ml";;
needs "Beal/beal_bose_cost.ml";;
needs "Beal/beal_bose_seed_basic.ml";;
needs "Beal/beal_profile_log_haar.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
needs "Beal/beal_bose_support_stieltjes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The seed bounds, the Bose distributions, the Bose measure.                *)
(* ------------------------------------------------------------------------- *)

let beal_bose_seed_bit_fee = new_definition
 `beal_bose_seed_bit_fee (q:num) = (lib_rlog (&q) + &1) / &q`;;

let beal_bose_seed_loss = new_definition
 `beal_bose_seed_loss (p:num) (h:real) (b:real) (s:real) =
    if p < beal_bose_seed_cutoff b
    then beal_bose_cost h
           (&(beal_bose_seed_q p (beal_bose_seed_cutoff b)) * s) +
         max h (&0) *
         beal_bose_seed_bit_fee (beal_bose_seed_q p (beal_bose_seed_cutoff b))
    else beal_bose_cost h s`;;

(* The distribution function: the right limits of the derivative of ff when  *)
(* that is monotone, the constant 0 otherwise                                *)
let beal_bose_cdf = new_definition
 `beal_bose_cdf (ff:real->real) (x:real) =
    if !x y. x <= y ==> beal_stieltjes_deriv ff x <= beal_stieltjes_deriv ff y
    then inf {beal_stieltjes_deriv ff y | y | x < y}
    else &0`;;

(* The zoom, as a density: the image of the measure of beal_bose_cdf ff      *)
(* under x |-> b / x for 0 < b, the zero measure otherwise                   *)
let beal_bose_zoom = new_definition
 `beal_bose_zoom (ff:real->real) (b:real) =
    \r. if &0 < b
        then beal_stieltjes_measure (beal_bose_cdf ff) (b / r) * b / r pow 2
        else &0`;;

let beal_lm_mu = new_definition
 `beal_lm_mu (Lm:beal_lm) (si:beal_sector) =
    beal_bose_zoom (\h. beal_lm_pot Lm si h (&1))`;;

(* ------------------------------------------------------------------------- *)
(* The typing of the densities.                                              *)
(* ------------------------------------------------------------------------- *)

(* the zoom is a measure, for every ff and b (from the support file) *)
let BEAL_BOSE_ZOOM_MEAS = prove
 (`!ff b. beal_meas (beal_bose_zoom ff b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_bose_zoom] THEN
  ASM_CASES_TAC `&0 < b` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC BEAL_STIELTJES_MAP_INV_MEAS THEN
    ASM_REWRITE_TAC[ETA_AX; BEAL_STIELTJES_MEASURE_MEAS];
    MATCH_MP_TAC BEAL_MEAS_CONST THEN REWRITE_TAC[REAL_LE_REFL]]);;

(* the zoom is the zero measure unless 0 < b *)
let BEAL_BOSE_ZOOM_NONPOS = prove
 (`!ff b. ~(&0 < b) ==> beal_bose_zoom ff b = (\r. &0)`,
  SIMP_TAC[beal_bose_zoom]);;

(* the Bose measure is a measure, for every model, sector and b *)
let BEAL_LM_MU_MEAS = prove
 (`!(Lm:beal_lm) si b. beal_meas (beal_lm_mu Lm si b)`,
  REWRITE_TAC[beal_lm_mu; BEAL_BOSE_ZOOM_MEAS]);;

(* ------------------------------------------------------------------------- *)
(* The law predicates on one local model.                                    *)
(* ------------------------------------------------------------------------- *)

(* The query laws (16 conjuncts) *)
let beal_lm_query_laws = new_definition
 `beal_lm_query_laws (p:num) (Lm:beal_lm) <=>
    (!si S a c s d.
        &0 <= s
        ==> beal_pc_probe_shift (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query Lm si S a c s) d =
            beal_lm_query Lm si S (a + d) (c + d) s) /\
    (!si sj S a c s.
        &0 <= s /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_res (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query Lm si S a c s) sj =
            beal_lm_query Lm sj S a c s) /\
    (!si S a c s.
        &0 <= s
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a)
              (beal_lm_query Lm si S a c s)) /\
    (!si S a c s.
        &0 <= s
        ==> beal_pc_probe_le
              (beal_lm_query Lm si S a c s)
              (beal_pc_probe_sup
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a)
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) c))) /\
    (!si S a b c s.
        &0 <= s /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r a <= beal_cone_temp r b)
        ==> beal_pc_probe_sup
              (beal_lm_query Lm si S a c s)
              (beal_pc_probe_tap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) b) =
            beal_lm_query Lm si S b c s) /\
    (!si S a c c' s s'.
        &0 <= s' /\
        s' <= s /\
        (!r. r IN beal_cone_sector_set si
             ==> beal_cone_temp r c <= beal_cone_temp r c')
        ==> beal_pc_probe_le (beal_lm_query Lm si S a c s)
                             (beal_lm_query Lm si S a c' s')) /\
    (!si S a c d s s' t.
        &0 <= s /\
        &0 <= s' /\
        &0 <= t /\
        t <= &1
        ==> beal_pc_probe_le
              (beal_lm_query Lm si S a ((&1 - t) % c + t % d)
                             ((&1 - t) * s + t * s'))
              (beal_pc_probe_sup (beal_lm_query Lm si S a c s)
                                 (beal_lm_query Lm si S a d s'))) /\
    (!si S a c s k u.
        &0 <= s /\
        u IN beal_lm_o Lm /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--k)
        ==> beal_pc_probe_pull (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_query Lm si S a c s) a
              (\i. beal_prof_shape_xscale S (beal_lm_r Lm i) (beal_lm_red Lm i u)) =
            beal_lm_query Lm si S a c (s + k)) /\
    (!si S S' a c s (m:num) (n:num) g.
        beal_prof_shape_unary m n S S' g /\
        &0 <= s
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                 (beal_lm_query Lm si S' a c (&n * s)) a
                 (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)))
              (beal_lm_query Lm si S a c (&m * s))) /\
    (!si S S' a c s (m:num) (n:num) g.
        beal_prof_shape_unary m n S S' g /\
        beal_prof_shape_unary_reflects (:B) m n S S' g /\
        &0 <= s
        ==> beal_pc_probe_pull (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
              (beal_lm_query Lm si S' a c (&n * s)) a
              (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)) =
            beal_lm_query Lm si S a c (&m * s)) /\
    (!W si S a c s x.
        &0 <= s /\
        beal_pc_world (beal_lm_series Lm) W /\
        beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x
        ==> (beal_pc_world_has W (beal_lm_query Lm si S a c s) x <=>
             !d. d < beal_prof_shape_dim S
                 ==> beal_pc_world_has W
                       (beal_lm_ask Lm si a c (&(beal_prof_shape_w S d) * s))
                       (\i z. beal_prof_shape_vec S (beal_lm_r Lm i) (x i z) d))) /\
    (!W si S S' S'' a c s t x y g.
        beal_prof_shape_bilin S S' S'' g /\
        &0 <= s /\
        &0 <= t /\
        beal_pc_world_has W (beal_lm_query Lm si S a c s) x /\
        beal_pc_world_has W (beal_lm_query Lm si S' a c t) y
        ==> beal_pc_world_has W (beal_lm_query Lm si S'' a c (s + t))
              (\i z. beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r Lm i)
                       (x i z) (y i z))) /\
    (!si a c s S.
        &0 <= s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (beal_lm_query Lm si S a c s) a)
              (\i. sum {d | d < beal_prof_shape_dim S}
                       (\d. beal_pc_probe_cap (beal_lm_series Lm) si
                              (\i. ring_additive_group (beal_lm_r Lm i))
                              (beal_lm_ask Lm si a c (&(beal_prof_shape_w S d) * s))
                              a i))) /\
    (!si c s u A x.
        beal_pc_envs A /\
        eventually
         (\i. beal_cone_env_typed (A i) si (x i) /\
              (!z. z IN beal_cone_env_carrier (A i) ==> x i z IN beal_lm_s Lm i))
         beal_lm_u /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\
        &0 <= s
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si (vec 0) c s)
                 (\i z. beal_lm_red Lm i (x i z)))
              (\i. beal_cone_leg_at_site (beal_lm_pm Lm)
                     (beal_cone_env_carrier (A i))
                     (beal_cone_leg_power (beal_lm_pm Lm)
                        (beal_cone_env_carrier (A i))
                        (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u (x i z)))
                     c)) /\
    (!si a c s u A x.
        beal_pc_envs A /\
        eventually
         (\i. beal_cone_env_typed (A i) si (x i) /\
              (!z. z IN beal_cone_env_carrier (A i) ==> x i z IN beal_lm_s Lm i))
         beal_lm_u /\
        u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\
        &0 <= s
        ==> beal_pc_read_realizes (beal_lm_series Lm) A
              (beal_pc_read_sup
                 (beal_pc_read_tap (beal_lm_series Lm) A a x)
                 (beal_pc_probe_read (beal_lm_series Lm) si
                    (\i. ring_additive_group (beal_lm_r Lm i)) A
                    (beal_lm_ask Lm si a c s)
                    (\i z. beal_lm_red Lm i (x i z))))
              (\i. beal_cone_body_add (beal_lm_pm Lm)
                     (beal_cone_env_carrier (A i))
                     (beal_cone_body_tap (beal_lm_pm Lm)
                        (beal_cone_env_carrier (A i)) a (x i))
                     (beal_cone_leg_at_site (beal_lm_pm Lm)
                        (beal_cone_env_carrier (A i))
                        (beal_cone_leg_power (beal_lm_pm Lm)
                           (beal_cone_env_carrier (A i))
                           (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u (x i z)))
                        c))) /\
    (!si a c s A (Y:idx->bool) f x.
        beal_pc_envs A /\
        FINITE Y /\
        (!i z. z IN beal_cone_env_carrier (A i) ==> f i z IN Y) /\
        eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u /\
        (!i y. y IN Y ==> x i y IN ring_carrier (beal_lm_r Lm i)) /\
        eventually
         (\i. !y z. y IN Y /\ z IN Y /\ ~(y = z)
                    ==> beal_cone_pm_av (beal_lm_pm Lm)
                          (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                             (beal_lm_lift Lm i (x i y))
                             (beal_lm_lift Lm i (x i z))) = &1)
         beal_lm_u /\
        &0 <= s
        ==> beal_pc_read_ub (beal_lm_series Lm) A
              (beal_pc_read_tap (beal_lm_series Lm) A c f)
              (beal_pc_probe_read (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i)) A
                 (beal_lm_ask Lm si a c s)
                 (\i z. x i (f i z)))
              (\i. (&(CARD Y) - &1) * s))`;;

(* The Bose laws: the query laws and 8 more (the seed law apart) *)
let beal_lm_bose_laws = new_definition
 `beal_lm_bose_laws (p:num) (Lm:beal_lm) <=>
    beal_lm_query_laws p Lm /\
    (!si b.
        beal_meas_le (beal_lm_mu Lm si b) beal_prof_log_haar) /\
    (!si b r.
        &0 < r
        ==> beal_meas_finite (beal_lm_mu Lm si b) {x | r <= x}) /\
    (!si b t.
        &0 < t
        ==> beal_meas_eq (beal_lm_mu Lm si (b * t))
                         (beal_meas_map_mul t (beal_lm_mu Lm si b))) /\
    (!si sj sk b.
        beal_cone_sector_split si sj sk
        ==> beal_meas_eq (beal_lm_mu Lm si b)
                         (\r. beal_lm_mu Lm sj b r + beal_lm_mu Lm sk b r)) /\
    (!si ps b.
        beal_cone_sector_partition si ps
        ==> beal_meas_eq (beal_lm_mu Lm si b)
                         (\r. sum ps (\sj. beal_lm_mu Lm sj b r))) /\
    (!si b h s.
        &0 < s
        ==> beal_meas_integrable_on (beal_lm_mu Lm si b) (:real)
              (\r. max (h - s / r) (&0))) /\
    (!si a h s b.
        &0 < b /\
        &0 < s
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (beal_lm_ask Lm si a (a + beal_cone_up h) (s / b)) a)
              (\i. beal_meas_integral_on (beal_lm_mu Lm si b) (:real)
                     (\r. max (h - s / r) (&0)))) /\
    (!si a h s.
        &0 < s
        ==> beal_asym_le beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (beal_lm_ask Lm si a (a + beal_cone_up h) s) a)
              (\i. beal_bose_cost h s))`;;

(* The seed law, which quantifies over all algebraically closed fields       *)
(* of characteristic 0: their type A is a phantom argument                   *)
let beal_lm_bose_laws_ask_seed = new_definition
 `beal_lm_bose_laws_ask_seed (cty:A->bool) (p:num) (Lm:beal_lm) <=>
    !si h b s (k:A ring) emb.
        algebraically_closed_field k /\
        ring_char k = 0 /\
        ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
        &0 < s
        ==> beal_asym_le beal_lm_u
              (beal_pc_probe_cap (beal_lm_series Lm) si
                 (\i. ring_additive_group (beal_lm_r Lm i))
                 (beal_lm_ask Lm si (vec 0) (beal_cone_up h) s) (vec 0))
              (\i. beal_pc_read_cost (beal_lm_series Lm)
                     (\i. beal_cone_env_atom si (beal_bose_seed b))
                     (beal_pc_probe_read (beal_lm_series Lm) si
                        (\i. ring_additive_group (beal_lm_r Lm i))
                        (\i. beal_cone_env_atom si (beal_bose_seed b))
                        (beal_lm_ask Lm si (vec 0) (beal_cone_up h) s)
                        (\i x. beal_lm_red Lm i (emb (beal_bose_seed_value k b x))))
                     i +
                   beal_bose_seed_loss p h b s)`;;

(* ------------------------------------------------------------------------- *)
(* The projections of the law predicates (proved by unfolding). A query law  *)
(* follows from the Bose laws by BEAL_LM_QUERY_LAWS_... after                *)
(* BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_QUERY_LAWS_SHIFT_QUERY = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si S a c s d.
                &0 <= s
                ==> beal_pc_probe_shift (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (beal_lm_query Lm si S a c s) d =
                    beal_lm_query Lm si S (a + d) (c + d) s`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_RES_QUERY = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si sj S a c s.
                &0 <= s /\
                beal_cone_sector_le sj si
                ==> beal_pc_probe_res (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (beal_lm_query Lm si S a c s) sj =
                    beal_lm_query Lm sj S a c s`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_TAP_LE_QUERY = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si S a c s.
                &0 <= s
                ==> beal_pc_probe_le
                      (beal_pc_probe_tap (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a)
                      (beal_lm_query Lm si S a c s)`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_QUERY_LE_TAPS = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si S a c s.
                &0 <= s
                ==> beal_pc_probe_le
                      (beal_lm_query Lm si S a c s)
                      (beal_pc_probe_sup
                         (beal_pc_probe_tap (beal_lm_series Lm) si
                            (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a)
                         (beal_pc_probe_tap (beal_lm_series Lm) si
                            (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) c))`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_QUERY_FLOOR = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si S a b c s.
                &0 <= s /\
                (!r. r IN beal_cone_sector_set si
                     ==> beal_cone_temp r a <= beal_cone_temp r b)
                ==> beal_pc_probe_sup
                      (beal_lm_query Lm si S a c s)
                      (beal_pc_probe_tap (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) b) =
                    beal_lm_query Lm si S b c s`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_QUERY_MONO = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si S a c c' s s'.
                &0 <= s' /\
                s' <= s /\
                (!r. r IN beal_cone_sector_set si
                     ==> beal_cone_temp r c <= beal_cone_temp r c')
                ==> beal_pc_probe_le (beal_lm_query Lm si S a c s)
                                     (beal_lm_query Lm si S a c' s')`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_QUERY_INTERP = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si S a c d s s' t.
                &0 <= s /\
                &0 <= s' /\
                &0 <= t /\
                t <= &1
                ==> beal_pc_probe_le
                      (beal_lm_query Lm si S a ((&1 - t) % c + t % d)
                                     ((&1 - t) * s + t * s'))
                      (beal_pc_probe_sup (beal_lm_query Lm si S a c s)
                                         (beal_lm_query Lm si S a d s'))`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_PULL_QUERY_SCALE = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si S a c s k u.
                &0 <= s /\
                u IN beal_lm_o Lm /\
                beal_cone_pm_av (beal_lm_pm Lm) u = exp(--k)
                ==> beal_pc_probe_pull (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (beal_lm_query Lm si S a c s) a
                      (\i. beal_prof_shape_xscale S (beal_lm_r Lm i) (beal_lm_red Lm i u)) =
                    beal_lm_query Lm si S a c (s + k)`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_PULL_QUERY_UNARY_LE = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si S S' a c s (m:num) (n:num) g.
                beal_prof_shape_unary m n S S' g /\
                &0 <= s
                ==> beal_pc_probe_le
                      (beal_pc_probe_pull (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                         (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                         (beal_lm_query Lm si S' a c (&n * s)) a
                         (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)))
                      (beal_lm_query Lm si S a c (&m * s))`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_PULL_QUERY_UNARY = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si S S' a c s (m:num) (n:num) g.
                beal_prof_shape_unary m n S S' g /\
                beal_prof_shape_unary_reflects (:B) m n S S' g /\
                &0 <= s
                ==> beal_pc_probe_pull (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (\i. beal_prof_shape_xgroup S' (beal_lm_r Lm i))
                      (beal_lm_query Lm si S' a c (&n * s)) a
                      (\i. beal_prof_shape_unary_xf S S' g (beal_lm_r Lm i)) =
                    beal_lm_query Lm si S a c (&m * s)`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_HAS_QUERY_BILIN = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !W si S S' S'' a c s t x y g.
                beal_prof_shape_bilin S S' S'' g /\
                &0 <= s /\
                &0 <= t /\
                beal_pc_world_has W (beal_lm_query Lm si S a c s) x /\
                beal_pc_world_has W (beal_lm_query Lm si S' a c t) y
                ==> beal_pc_world_has W (beal_lm_query Lm si S'' a c (s + t))
                      (\i z. beal_prof_shape_bilin_xf S S' S'' g (beal_lm_r Lm i)
                               (x i z) (y i z))`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_CAP_QUERY = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si a c s S.
                &0 <= s
                ==> beal_asym_eq beal_lm_u
                      (beal_pc_probe_cap (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                         (beal_lm_query Lm si S a c s) a)
                      (\i. sum {d | d < beal_prof_shape_dim S}
                               (\d. beal_pc_probe_cap (beal_lm_series Lm) si
                                      (\i. ring_additive_group (beal_lm_r Lm i))
                                      (beal_lm_ask Lm si a c (&(beal_prof_shape_w S d) * s))
                                      a i))`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_REALIZES_READ_ASK = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si c s u A x.
                beal_pc_envs A /\
                eventually
                 (\i. beal_cone_env_typed (A i) si (x i) /\
                      (!z. z IN beal_cone_env_carrier (A i) ==> x i z IN beal_lm_s Lm i))
                 beal_lm_u /\
                u IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
                beal_cone_pm_av (beal_lm_pm Lm) u = exp(--s) /\
                &0 <= s
                ==> beal_pc_read_realizes (beal_lm_series Lm) A
                      (beal_pc_probe_read (beal_lm_series Lm) si
                         (\i. ring_additive_group (beal_lm_r Lm i)) A
                         (beal_lm_ask Lm si (vec 0) c s)
                         (\i z. beal_lm_red Lm i (x i z)))
                      (\i. beal_cone_leg_at_site (beal_lm_pm Lm)
                             (beal_cone_env_carrier (A i))
                             (beal_cone_leg_power (beal_lm_pm Lm)
                                (beal_cone_env_carrier (A i))
                                (\z. ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) u (x i z)))
                             c)`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_QUERY_LAWS_UB_TAP_READ_ASK = prove
 (`!p (Lm:beal_lm).
        beal_lm_query_laws p Lm
        ==> !si a c s A (Y:idx->bool) f x.
                beal_pc_envs A /\
                FINITE Y /\
                (!i z. z IN beal_cone_env_carrier (A i) ==> f i z IN Y) /\
                eventually (\i. beal_cone_env_typed (A i) si (f i)) beal_lm_u /\
                (!i y. y IN Y ==> x i y IN ring_carrier (beal_lm_r Lm i)) /\
                eventually
                 (\i. !y z. y IN Y /\ z IN Y /\ ~(y = z)
                            ==> beal_cone_pm_av (beal_lm_pm Lm)
                                  (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                                     (beal_lm_lift Lm i (x i y))
                                     (beal_lm_lift Lm i (x i z))) = &1)
                 beal_lm_u /\
                &0 <= s
                ==> beal_pc_read_ub (beal_lm_series Lm) A
                      (beal_pc_read_tap (beal_lm_series Lm) A c f)
                      (beal_pc_probe_read (beal_lm_series Lm) si
                         (\i. ring_additive_group (beal_lm_r Lm i)) A
                         (beal_lm_ask Lm si a c s)
                         (\i z. x i (f i z)))
                      (\i. (&(CARD Y) - &1) * s)`,
  SIMP_TAC[beal_lm_query_laws]);;

let BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS = prove
 (`!p (Lm:beal_lm). beal_lm_bose_laws p Lm ==> beal_lm_query_laws p Lm`,
  SIMP_TAC[beal_lm_bose_laws]);;

let BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR = prove
 (`!p (Lm:beal_lm).
        beal_lm_bose_laws p Lm
        ==> !si b.
                beal_meas_le (beal_lm_mu Lm si b) beal_prof_log_haar`,
  SIMP_TAC[beal_lm_bose_laws]);;

let BEAL_LM_BOSE_LAWS_MU_ICI_LT_TOP = prove
 (`!p (Lm:beal_lm).
        beal_lm_bose_laws p Lm
        ==> !si b r.
                &0 < r
                ==> beal_meas_finite (beal_lm_mu Lm si b) {x | r <= x}`,
  SIMP_TAC[beal_lm_bose_laws]);;

let BEAL_LM_BOSE_LAWS_MU_MUL = prove
 (`!p (Lm:beal_lm).
        beal_lm_bose_laws p Lm
        ==> !si b t.
                &0 < t
                ==> beal_meas_eq (beal_lm_mu Lm si (b * t))
                                 (beal_meas_map_mul t (beal_lm_mu Lm si b))`,
  SIMP_TAC[beal_lm_bose_laws]);;

let BEAL_LM_BOSE_LAWS_MU_SPLIT = prove
 (`!p (Lm:beal_lm).
        beal_lm_bose_laws p Lm
        ==> !si sj sk b.
                beal_cone_sector_split si sj sk
                ==> beal_meas_eq (beal_lm_mu Lm si b)
                                 (\r. beal_lm_mu Lm sj b r + beal_lm_mu Lm sk b r)`,
  SIMP_TAC[beal_lm_bose_laws]);;

let BEAL_LM_BOSE_LAWS_INTEGRABLE_HINGE = prove
 (`!p (Lm:beal_lm).
        beal_lm_bose_laws p Lm
        ==> !si b h s.
                &0 < s
                ==> beal_meas_integrable_on (beal_lm_mu Lm si b) (:real)
                      (\r. max (h - s / r) (&0))`,
  SIMP_TAC[beal_lm_bose_laws]);;

let BEAL_LM_BOSE_LAWS_CAP_ASK = prove
 (`!p (Lm:beal_lm).
        beal_lm_bose_laws p Lm
        ==> !si a h s b.
                &0 < b /\
                &0 < s
                ==> beal_asym_eq beal_lm_u
                      (beal_pc_probe_cap (beal_lm_series Lm) si
                         (\i. ring_additive_group (beal_lm_r Lm i))
                         (beal_lm_ask Lm si a (a + beal_cone_up h) (s / b)) a)
                      (\i. beal_meas_integral_on (beal_lm_mu Lm si b) (:real)
                             (\r. max (h - s / r) (&0)))`,
  SIMP_TAC[beal_lm_bose_laws]);;

let BEAL_LM_BOSE_LAWS_ASK_SEED = prove
 (`!p (Lm:beal_lm).
        beal_lm_bose_laws_ask_seed (:A) p Lm
        ==> !si h b s (k:A ring) emb.
                algebraically_closed_field k /\
                ring_char k = 0 /\
                ring_homomorphism (k,beal_cone_pm_ring (beal_lm_pm Lm)) emb /\
                &0 < s
                ==> beal_asym_le beal_lm_u
                      (beal_pc_probe_cap (beal_lm_series Lm) si
                         (\i. ring_additive_group (beal_lm_r Lm i))
                         (beal_lm_ask Lm si (vec 0) (beal_cone_up h) s) (vec 0))
                      (\i. beal_pc_read_cost (beal_lm_series Lm)
                             (\i. beal_cone_env_atom si (beal_bose_seed b))
                             (beal_pc_probe_read (beal_lm_series Lm) si
                                (\i. ring_additive_group (beal_lm_r Lm i))
                                (\i. beal_cone_env_atom si (beal_bose_seed b))
                                (beal_lm_ask Lm si (vec 0) (beal_cone_up h) s)
                                (\i x. beal_lm_red Lm i (emb (beal_bose_seed_value k b x))))
                             i +
                           beal_bose_seed_loss p h b s)`,
  REWRITE_TAC[beal_lm_bose_laws_ask_seed]);;

type_invention_error := false;;
