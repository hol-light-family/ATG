(* ========================================================================= *)
(* The window laws of one scaled model: the eighteen rules of the profile    *)
(* probes beal_sm_win and beal_sm_view (constants, monotonicity, lattice     *)
(* operations, restriction, shift, lengths and capacities, the hinge, pulls  *)
(* along the maps of shapes, the product rule, Frobenius, the residue        *)
(* labels read from one logarithmic period, interpolation), as one           *)
(* predicate with its projections; and how the files above use the profile   *)
(* laws.                                                                     *)
(*                                                                           *)
(*   beal_sm_window_laws k v kappa Z                                         *)
(*                              the window laws of Z: the conjunction of     *)
(*                              the 18 rules                                 *)
(*   BEAL_SM_WINDOW_LAWS_...    the projections, one for each of 16 rules    *)
(*                              (below such a rule is named by the suffix):  *)
(*     _WIN_CONST, _WIN_MONO_AE, _WIN_SUP, _WIN_RAISE, _WIN_RES,             *)
(*     _WIN_SHIFT, _WIN_LEN_SUB, _WIN_CAP_MU, _WIN_HINGE, _WIN_PULL_SCALE,   *)
(*     _WIN_PULL_UNARY_LE, _WIN_PULL_UNARY, _WIN_PULL_BILIN_LE,              *)
(*     _HAS_VIEW_BILIN_MIXED, _AT_OF_WIN, _INTERP_VIEW                       *)
(*                                                                           *)
(* Encoding (as for the laws of Beal/beal_bose.ml).                          *)
(* - The window laws are about ONE scaled model: the predicate               *)
(*   beal_sm_window_laws k v kappa Z, the conjunction of the 18 rules, with  *)
(*   one projection theorem for each of 16 rules (proved by unfolding). k,   *)
(*   v, kappa are arguments because two rules mention the residue prime of v *)
(*   and kappa. The typing hypothesis beal_sm_scaled_model k v kappa Z is    *)
(*   NOT a conjunct: it is the hypothesis of the law BEAL_PROFILES_LAWS.     *)
(*   The rules are claimed only under it; nothing is claimed for other       *)
(*   tuples.                                                                 *)
(* - The series is beal_sm_series Z; a total index is z; the family of       *)
(*   groups of beal_sm_win Z si S .. and beal_sm_view Z c S .. is            *)
(*   \z. beal_prof_shape_xgroup S (beal_sm_r Z z)                            *)
(*   (Beal/beal_profile_definitions.ml); the second and third shapes are     *)
(*   S', S'' (T is a HOL constant); the height a is beal_cone_up a.          *)
(* - An equation between probes is HOL equality (both sides are normalized   *)
(*   probes when Z is a scaled model: BEAL_SM_WIN, BEAL_SM_VIEW and the      *)
(*   typing laws of the calculus); P <= Q is beal_pc_probe_le P Q, the sup   *)
(*   beal_pc_probe_sup, the inf beal_pc_probe_inf at the family.             *)
(* - Asymptotic quantities: lengths and capacities (beal_pc_probe_len,       *)
(*   beal_pc_probe_cap) are sequences on beal_sm_iota; an equation between   *)
(*   them is beal_asym_eq (beal_sm_uu Z) (the net of the series:             *)
(*   BEAL_SM_SERIES_U); a constant c is \z. c; the difference of two         *)
(*   lengths is pointwise.                                                   *)
(* - Measures: a radial profile is f with beal_prof_radial a f; almost       *)
(*   everywhere for the logarithmic measure is                               *)
(*   beal_meas_ae beal_prof_log_haar; integrability and the integral for it  *)
(*   are beal_meas_integrable_on beal_prof_log_haar (:real) f and            *)
(*   beal_meas_integral_on beal_prof_log_haar (:real) f; the integral of     *)
(*   _WIN_CAP_MU is beal_meas_integral_on                                    *)
(*   (beal_lm_mu_shape (beal_sm_lab Z (FST z)) si S (beal_sm_b Z (FST z)))   *)
(*   (:real); the dimension of a shape is beal_prof_shape_dim S; the mass    *)
(*   of a sector is beal_cone_sector_mass si.                                *)
(* - _WIN_HINGE: the right-hand side is the pack of the queries of the       *)
(*   laboratories, in the form of the definition of beal_sm_win (the same    *)
(*   u, v, lab and curried family), so that the laws of beal_pc_probe_pack   *)
(*   apply to it.                                                            *)
(* - _WIN_PULL_SCALE: the scalars are c:beal_sm_iota->idx with               *)
(*   !z. c z IN ring_carrier (beal_sm_r Z z) (the predicate                  *)
(*   beal_sm_val Z c d gives it only eventually, and the map of a pull is    *)
(*   typed at EVERY index); the scaling by c z on the carrier is             *)
(*   beal_prof_shape_xscale S (beal_sm_r Z z) (c z).                         *)
(* - _WIN_PULL_UNARY_LE, _WIN_PULL_UNARY: a unary map of shapes is g with    *)
(*   beal_prof_shape_unary m n S S' g, m and n natural numbers; its map on   *)
(*   the carriers is beal_prof_shape_unary_xf S S' g (beal_sm_r Z z); that   *)
(*   it reflects is beal_prof_shape_unary_reflects (:B) m n S S' g at the    *)
(*   type B of the arena (as in BEAL_LM_QUERY_LAWS_PULL_QUERY_UNARY of       *)
(*   Beal/beal_bose.ml, from which it is proved); the scaled argument is     *)
(*   &n / &m * r.                                                            *)
(* - _WIN_PULL_BILIN_LE: c is typed at every index,                          *)
(*   !z. c z IN beal_prof_shape_x S (beal_sm_r Z z); the map of the pull is  *)
(*   beal_prof_shape_bilin_xf S S' S'' g (beal_sm_r Z z) (c z).              *)
(* - _HAS_VIEW_BILIN_MIXED: the floors are u, v' (v is the place); the       *)
(*   bilinear map is be; the energy inequality is                            *)
(*   beal_prof_energy_le si sj (beal_cut_j c) f g h. The hypotheses          *)
(*   beal_pc_world_has W .. x and beal_pc_world_has W .. y carry the world   *)
(*   and the typing of x and y (probes are normalized).                      *)
(* - The Frobenius rule: x is typed by its hypothesis; the power is          *)
(*   ring_pow (beal_sm_r Z z) (x z w) q; the residue prime is                *)
(*   tr_arith_fin_place_res_prime k v and its logarithm is log (the term of  *)
(*   BEAL_SM_VAL_P; the residue prime of a place is positive); the scaled    *)
(*   argument is &q * r.                                                     *)
(* - _AT_OF_WIN: the index set of the labels is a finite nonempty set Y of   *)
(*   idx (FINITE Y, ~(Y = {})); the labels are l:I->idx->B, used at          *)
(*   y IN Y; the operations on B are those of beal_sm_ring Z; x is typed by  *)
(*   beal_pc_val (\z. Y) x, an EXPLICIT hypothesis: the hypothesis           *)
(*   beal_pc_world_has W .. (\z w. beal_sm_red Z z (l (FST z) (x z w)))      *)
(*   types the reduced value only, and beal_pc_world_at is not normalized.   *)
(*   That s covers at q is beal_prof_covers (&q) s.                          *)
(* - _INTERP_VIEW: the environments are A with beal_pc_envs A;               *)
(*   x:beal_sm_iota->idx->idx is typed at EVERY index on the carriers (the   *)
(*   map of a reading); t in [0,1] is &0 <= t /\ t <= &1; the floor m is a   *)
(*   real number.                                                            *)
(*                                                                           *)
(* THE PROFILE LAWS: every scaled model has the window laws. This is a       *)
(* theorem of Beal/beal_profile_existence.ml:                                *)
(*   BEAL_PROFILES_LAWS    !(k:K ring) v kappa (Z:beal_sm).                  *)
(*                             beal_sm_scaled_model k v kappa Z              *)
(*                             ==> beal_sm_window_laws k v kappa Z           *)
(* This file has no statement that the laws hold.                            *)
(* HOW A FILE ABOVE USES THEM:                                               *)
(*  1. A statement about ONE scaled model with the window laws has the       *)
(*     HYPOTHESIS beal_sm_window_laws k v kappa Z, next to the typing        *)
(*     beal_sm_scaled_model k v kappa Z. In its proof the rules are          *)
(*     BEAL_SM_WINDOW_LAWS_... applied to that hypothesis. A file with such  *)
(*     statements only needs Beal/beal_profile_rules.ml, not                 *)
(*     Beal/beal_profile_existence.ml.                                       *)
(*  2. A statement of a file that builds scaled models or quantifies over    *)
(*     them uses the profile laws: it has the typing hypotheses only and     *)
(*     never beal_sm_window_laws as a hypothesis. In its proof the window    *)
(*     laws of a scaled model Z are MATCH_MP BEAL_PROFILES_LAWS of the       *)
(*     typing of Z, and a statement of the first kind is applied with that.  *)
(*     The file needs Beal/beal_profile_existence.ml (the needs line stands  *)
(*     at its place among the needs lines, with the comment: the profile     *)
(*     laws), and its head names the profile laws under Inputs. No load      *)
(*     cycle arises: no file below Beal/beal_profile_existence.ml uses the   *)
(*     profile laws.                                                         *)
(*  3. Some statements of the second kind are proved through an auxiliary    *)
(*     lemma (BEAL_JETS_LOWER_OF_LAWS of Beal/beal_jets_lower.ml and others  *)
(*     named .._OF_LAWS) with the explicit hypothesis                        *)
(*     beal_sm_window_laws k v kappa Z for the models it uses, from which    *)
(*     the statement follows by MATCH_MP with BEAL_PROFILES_LAWS.            *)
(*  4. Where such a statement also uses the Bose laws, they are treated as   *)
(*     the head of Beal/beal_bose.ml says: no hypothesis, and the needs      *)
(*     line of Beal/beal_bose_existence.ml.                                  *)
(*                                                                           *)
(* Inputs: Beal/beal_profile_definitions.ml (beal_sm_win, beal_sm_view;      *)
(* through it the series, the cuts, beal_prof_energy_le, beal_prof_covers,   *)
(* beal_lm_mu_shape and beal_lm_query, the public constants of the probe     *)
(* calculus), Beal/beal_scaled_model_val.ml (beal_sm_val).                   *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_definitions.ml";;
needs "Beal/beal_scaled_model_val.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The window laws of one scaled model.                                      *)
(* ------------------------------------------------------------------------- *)

(* The conjunction of the 18 rules *)
let beal_sm_window_laws = new_definition
 `beal_sm_window_laws (k:K ring) (v:K->bool) (kappa:real) (Z:beal_sm) <=>
    (!si S a.
        beal_sm_win Z si S a (\r. a) =
        beal_pc_probe_tap (beal_sm_series Z) si
          (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up a)) /\
    (!si S a b f g.
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        a <= b /\
        beal_meas_ae beal_prof_log_haar (\r. f r <= g r)
        ==> beal_pc_probe_le (beal_sm_win Z si S a f) (beal_sm_win Z si S b g)) /\
    (!si S a f g.
        beal_prof_radial a f /\
        beal_prof_radial a g
        ==> beal_pc_probe_sup (beal_sm_win Z si S a f) (beal_sm_win Z si S a g) =
            beal_sm_win Z si S a (\r. max (f r) (g r))) /\
    (!si S a f g.
        beal_prof_radial a f /\
        beal_prof_radial a g
        ==> beal_pc_probe_inf (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f) (beal_sm_win Z si S a g) =
            beal_sm_win Z si S a (\r. min (f r) (g r))) /\
    (!si S a b f.
        beal_prof_radial a f /\
        a <= b
        ==> beal_pc_probe_sup (beal_sm_win Z si S a f)
              (beal_pc_probe_tap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up b)) =
            beal_sm_win Z si S b (\r. max b (f r))) /\
    (!si sj S a f.
        beal_prof_radial a f /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_res (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f) sj =
            beal_sm_win Z sj S a f) /\
    (!si S a f t.
        beal_prof_radial a f
        ==> beal_pc_probe_shift (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f) (beal_cone_up t) =
            beal_sm_win Z si S (a + t) (\r. f r + t)) /\
    (!si S a f g.
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        beal_meas_integrable_on beal_prof_log_haar (:real) (\r. f r - g r)
        ==> beal_asym_eq (beal_sm_uu Z)
              (\z. beal_pc_probe_len (beal_sm_series Z) si
                     (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                     (beal_sm_win Z si S a f) z -
                   beal_pc_probe_len (beal_sm_series Z) si
                     (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                     (beal_sm_win Z si S a g) z)
              (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass si *
                   beal_meas_integral_on beal_prof_log_haar (:real)
                     (\r. f r - g r))) /\
    (!si S a f.
        beal_prof_radial a f
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (beal_sm_win Z si S a f) (beal_cone_up a))
              (\z. beal_meas_integral_on
                     (beal_lm_mu_shape (beal_sm_lab Z (FST z)) si S
                        (beal_sm_b Z (FST z)))
                     (:real) (\r. f r - a))) /\
    (!si S a b s.
        &0 < s
        ==> beal_sm_win Z si S a (\r. max a (b - s / r)) =
            beal_pc_probe_pack (beal_sm_u Z) beal_lm_u
              (\i j. beal_lm_pm (beal_sm_lab Z i)) si
              (\i j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
              (\i. beal_lm_query (beal_sm_lab Z i) si S (beal_cone_up a)
                     (beal_cone_up b) (s / beal_sm_b Z i))) /\
    (!si S a f c d.
        beal_prof_radial a f /\
        (!z. c z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z c d
        ==> beal_pc_probe_pull (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f) (beal_cone_up a)
              (\z. beal_prof_shape_xscale S (beal_sm_r Z z) (c z)) =
            beal_sm_win Z si S a (\r. max a (f r - d / r))) /\
    (!si S S' (m:num) (n:num) a f g.
        beal_prof_radial a f /\
        beal_prof_shape_unary m n S S' g /\
        0 < m /\
        0 < n
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
                 (beal_sm_win Z si S' a f) (beal_cone_up a)
                 (\z. beal_prof_shape_unary_xf S S' g (beal_sm_r Z z)))
              (beal_sm_win Z si S a (\r. f (&n / &m * r)))) /\
    (!si S S' (m:num) (n:num) a f g.
        beal_prof_radial a f /\
        beal_prof_shape_unary m n S S' g /\
        0 < m /\
        0 < n /\
        beal_prof_shape_unary_reflects (:B) m n S S' g
        ==> beal_pc_probe_pull (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
              (beal_sm_win Z si S' a f) (beal_cone_up a)
              (\z. beal_prof_shape_unary_xf S S' g (beal_sm_r Z z)) =
            beal_sm_win Z si S a (\r. f (&n / &m * r))) /\
    (!si S S' S'' a f g c.
        beal_prof_radial a f /\
        beal_prof_shape_bilin S S' S'' g /\
        (!z. c z IN beal_prof_shape_x S (beal_sm_r Z z))
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
                 (\z. beal_prof_shape_xgroup S'' (beal_sm_r Z z))
                 (beal_sm_win Z si S'' a f) (beal_cone_up a)
                 (\z. beal_prof_shape_bilin_xf S S' S'' g (beal_sm_r Z z) (c z)))
              (beal_sm_win Z si S' a f)) /\
    (!W si sj c S S' S'' u v' a f g h be x y.
        beal_prof_radial u f /\
        beal_prof_radial v' g /\
        beal_prof_radial a h /\
        a <= u /\
        a <= v' /\
        beal_cone_sector_le si (beal_cut_i c) /\
        beal_cone_sector_le sj (beal_cut_i c) /\
        beal_prof_energy_le si sj (beal_cut_j c) f g h /\
        beal_prof_shape_bilin S S' S'' be /\
        beal_pc_world_has W (beal_sm_win Z si S u f) x /\
        beal_pc_world_has W (beal_sm_win Z sj S' v' g) y
        ==> beal_pc_world_has W (beal_sm_view Z c S'' a h)
              (\z w. beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r Z z)
                       (x z w) (y z w))) /\
    (!W si a f (q:num) x.
        beal_prof_radial a f /\
        (!r. &0 < r
             ==> r * (f r - a) <=
                 kappa * log(&(tr_arith_fin_place_res_prime k v))) /\
        (?n:num. q = tr_arith_fin_place_res_prime k v EXP n) /\
        beal_pc_world_has W
          (beal_sm_win Z si Beal_shape_id a (\r. f (&q * r))) x
        ==> beal_pc_world_has W (beal_sm_win Z si Beal_shape_id a f)
              (\z w. ring_pow (beal_sm_r Z z) (x z w) q)) /\
    (!W (Y:idx->bool) si s (q:num) l x t.
        FINITE Y /\
        ~(Y = {}) /\
        beal_prof_is_band s /\
        (?n:num. 0 < n /\ q = tr_arith_fin_place_res_prime k v EXP n) /\
        beal_prof_covers (&q) s /\
        eventually
         (\i. (!y. y IN Y ==> l i y IN beal_lm_o (beal_sm_lab Z i)) /\
              (!y. y IN Y
                   ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                         (ring_sub (beal_sm_ring Z)
                            (ring_pow (beal_sm_ring Z) (l i y) q) (l i y)) < &1) /\
              (!y y'. y IN Y /\ y' IN Y /\ ~(y = y')
                      ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                            (ring_sub (beal_sm_ring Z) (l i y) (l i y')) = &1))
         (beal_sm_u Z) /\
        beal_pc_val (\z. Y) x /\
        beal_pc_world_has W
          (beal_sm_win Z si Beal_shape_id (&0) (beal_prof_rise (&0) t s))
          (\z w. beal_sm_red Z z (l (FST z) (x z w)))
        ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t) x) /\
    (!c S a b m f g h t A x.
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        beal_prof_radial m h /\
        &0 <= t /\
        t <= &1 /\
        (!r. &0 < r ==> h r <= (&1 - t) * f r + t * g r) /\
        beal_pc_envs A /\
        (!z y. y IN beal_cone_env_carrier (A z)
               ==> x z y IN beal_prof_shape_x S (beal_sm_r Z z)) /\
        eventually (\z. beal_cone_env_typed (A z) (beal_cut_i c) (x z))
                   (beal_sm_uu Z)
        ==> beal_pc_read_interp (beal_sm_series Z) A t
              (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                 (beal_sm_view Z c S a f) x)
              (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                 (beal_sm_view Z c S b g) x)
              (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                 (beal_sm_view Z c S m h) x))`;;

(* ------------------------------------------------------------------------- *)
(* The projections (proved by unfolding): BEAL_SM_WINDOW_LAWS_..., one for   *)
(* each of 16 of the 18 rules.                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_WINDOW_LAWS_WIN_CONST = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S a.
                beal_sm_win Z si S a (\r. a) =
                beal_pc_probe_tap (beal_sm_series Z) si
                  (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up a)`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_MONO_AE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S a b f g.
                beal_prof_radial a f /\
                beal_prof_radial b g /\
                a <= b /\
                beal_meas_ae beal_prof_log_haar (\r. f r <= g r)
                ==> beal_pc_probe_le (beal_sm_win Z si S a f) (beal_sm_win Z si S b g)`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_SUP = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S a f g.
                beal_prof_radial a f /\
                beal_prof_radial a g
                ==> beal_pc_probe_sup (beal_sm_win Z si S a f) (beal_sm_win Z si S a g) =
                    beal_sm_win Z si S a (\r. max (f r) (g r))`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_RAISE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S a b f.
                beal_prof_radial a f /\
                a <= b
                ==> beal_pc_probe_sup (beal_sm_win Z si S a f)
                      (beal_pc_probe_tap (beal_sm_series Z) si
                         (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up b)) =
                    beal_sm_win Z si S b (\r. max b (f r))`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_RES = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si sj S a f.
                beal_prof_radial a f /\
                beal_cone_sector_le sj si
                ==> beal_pc_probe_res (beal_sm_series Z) si
                      (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                      (beal_sm_win Z si S a f) sj =
                    beal_sm_win Z sj S a f`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_SHIFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S a f t.
                beal_prof_radial a f
                ==> beal_pc_probe_shift (beal_sm_series Z) si
                      (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                      (beal_sm_win Z si S a f) (beal_cone_up t) =
                    beal_sm_win Z si S (a + t) (\r. f r + t)`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_LEN_SUB = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S a f g.
                beal_prof_radial a f /\
                beal_prof_radial a g /\
                beal_meas_integrable_on beal_prof_log_haar (:real) (\r. f r - g r)
                ==> beal_asym_eq (beal_sm_uu Z)
                      (\z. beal_pc_probe_len (beal_sm_series Z) si
                             (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                             (beal_sm_win Z si S a f) z -
                           beal_pc_probe_len (beal_sm_series Z) si
                             (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                             (beal_sm_win Z si S a g) z)
                      (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass si *
                           beal_meas_integral_on beal_prof_log_haar (:real)
                             (\r. f r - g r))`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_CAP_MU = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S a f.
                beal_prof_radial a f
                ==> beal_asym_eq (beal_sm_uu Z)
                      (beal_pc_probe_cap (beal_sm_series Z) si
                         (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                         (beal_sm_win Z si S a f) (beal_cone_up a))
                      (\z. beal_meas_integral_on
                             (beal_lm_mu_shape (beal_sm_lab Z (FST z)) si S
                                (beal_sm_b Z (FST z)))
                             (:real) (\r. f r - a))`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_HINGE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S a b s.
                &0 < s
                ==> beal_sm_win Z si S a (\r. max a (b - s / r)) =
                    beal_pc_probe_pack (beal_sm_u Z) beal_lm_u
                      (\i j. beal_lm_pm (beal_sm_lab Z i)) si
                      (\i j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
                      (\i. beal_lm_query (beal_sm_lab Z i) si S (beal_cone_up a)
                             (beal_cone_up b) (s / beal_sm_b Z i))`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_PULL_SCALE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S a f c d.
                beal_prof_radial a f /\
                (!z. c z IN ring_carrier (beal_sm_r Z z)) /\
                beal_sm_val Z c d
                ==> beal_pc_probe_pull (beal_sm_series Z) si
                      (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                      (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                      (beal_sm_win Z si S a f) (beal_cone_up a)
                      (\z. beal_prof_shape_xscale S (beal_sm_r Z z) (c z)) =
                    beal_sm_win Z si S a (\r. max a (f r - d / r))`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_PULL_UNARY_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S S' (m:num) (n:num) a f g.
                beal_prof_radial a f /\
                beal_prof_shape_unary m n S S' g /\
                0 < m /\
                0 < n
                ==> beal_pc_probe_le
                      (beal_pc_probe_pull (beal_sm_series Z) si
                         (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                         (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
                         (beal_sm_win Z si S' a f) (beal_cone_up a)
                         (\z. beal_prof_shape_unary_xf S S' g (beal_sm_r Z z)))
                      (beal_sm_win Z si S a (\r. f (&n / &m * r)))`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_PULL_UNARY = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S S' (m:num) (n:num) a f g.
                beal_prof_radial a f /\
                beal_prof_shape_unary m n S S' g /\
                0 < m /\
                0 < n /\
                beal_prof_shape_unary_reflects (:B) m n S S' g
                ==> beal_pc_probe_pull (beal_sm_series Z) si
                      (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                      (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
                      (beal_sm_win Z si S' a f) (beal_cone_up a)
                      (\z. beal_prof_shape_unary_xf S S' g (beal_sm_r Z z)) =
                    beal_sm_win Z si S a (\r. f (&n / &m * r))`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_WIN_PULL_BILIN_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !si S S' S'' a f g c.
                beal_prof_radial a f /\
                beal_prof_shape_bilin S S' S'' g /\
                (!z. c z IN beal_prof_shape_x S (beal_sm_r Z z))
                ==> beal_pc_probe_le
                      (beal_pc_probe_pull (beal_sm_series Z) si
                         (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
                         (\z. beal_prof_shape_xgroup S'' (beal_sm_r Z z))
                         (beal_sm_win Z si S'' a f) (beal_cone_up a)
                         (\z. beal_prof_shape_bilin_xf S S' S'' g (beal_sm_r Z z) (c z)))
                      (beal_sm_win Z si S' a f)`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_HAS_VIEW_BILIN_MIXED = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !W si sj c S S' S'' u v' a f g h be x y.
                beal_prof_radial u f /\
                beal_prof_radial v' g /\
                beal_prof_radial a h /\
                a <= u /\
                a <= v' /\
                beal_cone_sector_le si (beal_cut_i c) /\
                beal_cone_sector_le sj (beal_cut_i c) /\
                beal_prof_energy_le si sj (beal_cut_j c) f g h /\
                beal_prof_shape_bilin S S' S'' be /\
                beal_pc_world_has W (beal_sm_win Z si S u f) x /\
                beal_pc_world_has W (beal_sm_win Z sj S' v' g) y
                ==> beal_pc_world_has W (beal_sm_view Z c S'' a h)
                      (\z w. beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r Z z)
                               (x z w) (y z w))`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_AT_OF_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !W (Y:idx->bool) si s (q:num) l x t.
                FINITE Y /\
                ~(Y = {}) /\
                beal_prof_is_band s /\
                (?n:num. 0 < n /\ q = tr_arith_fin_place_res_prime k v EXP n) /\
                beal_prof_covers (&q) s /\
                eventually
                 (\i. (!y. y IN Y ==> l i y IN beal_lm_o (beal_sm_lab Z i)) /\
                      (!y. y IN Y
                           ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                 (ring_sub (beal_sm_ring Z)
                                    (ring_pow (beal_sm_ring Z) (l i y) q) (l i y)) < &1) /\
                      (!y y'. y IN Y /\ y' IN Y /\ ~(y = y')
                              ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                    (ring_sub (beal_sm_ring Z) (l i y) (l i y')) = &1))
                 (beal_sm_u Z) /\
                beal_pc_val (\z. Y) x /\
                beal_pc_world_has W
                  (beal_sm_win Z si Beal_shape_id (&0) (beal_prof_rise (&0) t s))
                  (\z w. beal_sm_red Z z (l (FST z) (x z w)))
                ==> beal_pc_world_at (beal_sm_series Z) W (beal_cone_up t) x`,
  SIMP_TAC[beal_sm_window_laws]);;

let BEAL_SM_WINDOW_LAWS_INTERP_VIEW = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_window_laws k v kappa Z
        ==> !c S a b m f g h t A x.
                beal_prof_radial a f /\
                beal_prof_radial b g /\
                beal_prof_radial m h /\
                &0 <= t /\
                t <= &1 /\
                (!r. &0 < r ==> h r <= (&1 - t) * f r + t * g r) /\
                beal_pc_envs A /\
                (!z y. y IN beal_cone_env_carrier (A z)
                       ==> x z y IN beal_prof_shape_x S (beal_sm_r Z z)) /\
                eventually (\z. beal_cone_env_typed (A z) (beal_cut_i c) (x z))
                           (beal_sm_uu Z)
                ==> beal_pc_read_interp (beal_sm_series Z) A t
                      (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i c)
                         (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                         (beal_sm_view Z c S a f) x)
                      (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i c)
                         (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                         (beal_sm_view Z c S b g) x)
                      (beal_pc_probe_read (beal_sm_series Z) (beal_cut_i c)
                         (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                         (beal_sm_view Z c S m h) x)`,
  SIMP_TAC[beal_sm_window_laws]);;

type_invention_error := false;;
