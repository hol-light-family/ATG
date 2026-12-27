(* ========================================================================= *)
(* THE LAW FILE: the 20 laws of ordinary prices and cone prices (the laws    *)
(* of costs), each quantified over all price models and all finite index     *)
(* sets.                                                                     *)
(*                                                                           *)
(* There is no HOL constant for the conjunction of the laws: each law is     *)
(* the theorem BEAL_CONE_COSTS_<LAW> of this file, closed, with all the      *)
(* typing as hypotheses. Every file that uses a law has the line             *)
(* needs Beal/beal_cone.ml.                                                  *)
(*                                                                           *)
(* THE PROOFS: each law is proved in the file of its subject as the theorem  *)
(* BEAL_CONE_PROOF_<X>, in the form of the law, and is proved here by        *)
(* citation (MATCH_ACCEPT_TAC):                                              *)
(*   BEAL_CONE_COSTS_ORD_EQ, _ORD_PI                                         *)
(*                                       Beal/beal_cone_ordinary.ml          *)
(*   _TENDSTO_COST, _COST_SHIFT, _DRIFT, _DRIFT_MIX,                         *)
(*   _COST_TAP_ZERO, _COST_ISO, _COST_PROD, _COST_PI, _COST_ATOM,            *)
(*   _COST_SLIDE                         Beal/beal_cone_limit.ml             *)
(*   _COST_TAPS_LE, _COST_TAPS_EQ, _FREE_LOW                                 *)
(*                                       Beal/beal_cone_entropy.ml           *)
(*   _ORD_SLIDE (BEAL_CONE_PROOF_SLIDE_ORD)  Beal/beal_cone_slide.ml         *)
(*   _WIRE, _LEG_DISCOUNT                Beal/beal_cone_wire.ml              *)
(*   _ORD_BATCH_LE                       Beal/beal_cone_projection.ml        *)
(*   _CONCENTRATION                      Beal/beal_cone_concentration.ml     *)
(* with two exceptions, where the cited theorem has fewer hypotheses than    *)
(* the law, so that one more step discharges the hypotheses of the law:      *)
(*   _ORD_SLIDE      BEAL_CONE_PROOF_SLIDE_ORD has no nonemptiness and no    *)
(*                   separation                                              *)
(*   _DRIFT_MIX      BEAL_CONE_PROOF_DRIFT_MIX has no hypothesis             *)
(* No file that this file needs may use a law: the theorems of the files     *)
(* below it that use laws are in Beal/beal_cone_costs_b.ml and               *)
(* Beal/beal_cone_convexity_b.ml, which need this file.                      *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_price.ml and the files below it).        *)
(* - A price model is L:beal_pm with beal_cone_price_model L; a finite       *)
(*   nonempty index set is X:idx->bool with FINITE X /\ ~(X = {}), in that   *)
(*   order after the price model; then the typing of the data (a body b on   *)
(*   X is beal_cone_body L X b; an environment A on X is                     *)
(*   beal_cone_env_carrier A = X; rows R on X are beal_cone_rows R /\        *)
(*   beal_cone_rows_carrier R = X; a leg M on X is beal_cone_leg L X M; a    *)
(*   finite set S of points of the plane is FINITE S; a map f from Y to X    *)
(*   is !y. y IN Y ==> f y IN X); then the other hypotheses.                 *)
(* - The relations and operations of bodies are beal_cone_body_sep L X b     *)
(*   (separation), b SUBSET c (the order), beal_cone_body_add L X b c,       *)
(*   beal_cone_body_comap L X Y b f, beal_cone_body_shift L X b a; the       *)
(*   identity map is \x:idx. x; the origin of the plane is vec 0.            *)
(* - Products: the product of X and Y is ixprod X Y with ixfst, ixsnd; a     *)
(*   finite product of index sets is ixpi J X with the coordinates           *)
(*   \x. ixapp J x i. In BEAL_CONE_COSTS_ORD_PI the index set J has any      *)
(*   type C; in _COST_PI it is K:idx->bool, the index type of                *)
(*   beal_cone_env_pi. A bijection e from X to Y is e with BIJ e X Y.        *)
(* - The logarithm is lib_rlog (equal to log on positive arguments:          *)
(*   LIB_RLOG_POS); the number of elements of X is CARD X (X is finite in    *)
(*   every law that mentions it); a limit for r to infinity is               *)
(*   (f ---> l) at_posinfinity, and for all sufficiently large r is          *)
(*   eventually (\r. ..) at_posinfinity.                                     *)
(* - Words of length n over X are codes in ixpow X n with letters            *)
(*   ixapp {i | i < n} w i; a finite set s of words is s SUBSET ixpow X n.   *)
(*                                                                           *)
(* Notes on single laws.                                                     *)
(* - BEAL_CONE_COSTS_DRIFT: the price model L does not occur in the          *)
(*   conclusion; beal_cone_price_model L is a hypothesis whose type variable *)
(*   occurs nowhere else (the proof goes through cone prices). In _DRIFT and *)
(*   _DRIFT_MIX the carrier does not occur in the conclusion and is not a    *)
(*   variable: the hypotheses are on beal_cone_rows_carrier R,               *)
(*   beal_cone_env_carrier A.                                                *)
(* - _COST_TAPS_LE: the Kraft hypothesis is for every finite subset y of     *)
(*   the range IMAGE f X; the sum over X is sum X.                           *)
(* - _FREE_LOW: the inner quantifiers (Y, A, f, c, tt with their             *)
(*   hypotheses) are one quantifier block with one implication.              *)
(* - _COST_SLIDE, _ORD_SLIDE: the three bodies are not typed separately:     *)
(*   beal_cone_body_slide implies it (BEAL_CONE_BODY_SLIDE_BODY).            *)
(* - _WIRE: the index set of the generating family is a finite set J of any  *)
(*   type C (num for the powers in Beal/beal_degree_power_body.ml). The      *)
(*   typing of f (values in the carrier) follows from the other hypotheses   *)
(*   and is not stated.                                                      *)
(* - _LEG_DISCOUNT: u is in the carrier and not ring_0; the multiple of f    *)
(*   by u is \x. ring_mul .. u (f x).                                        *)
(* - _ORD_BATCH_LE, _CONCENTRATION: batches as in Beal/beal_cone_price.ml;   *)
(*   payoffs are f:idx->real, nonnegative on X.                              *)
(* Inputs: Beal/beal_cone_costs.ml (the definitions that the laws mention:   *)
(* through it Beal/beal_cone_price.ml, _separation, _at_site, _tap,          *)
(* _environment, _leg, _body); the files of the proofs:                      *)
(* Beal/beal_cone_ordinary.ml, _wire.ml, _slide.ml, _limit.ml,               *)
(* _projection.ml, _concentration.ml, _entropy.ml.                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone_entropy.ml";;
needs "Beal/beal_cone_limit.ml";;
needs "Beal/beal_cone_slide.ml";;
needs "Beal/beal_cone_ordinary.ml";;
needs "Beal/beal_cone_wire.ml";;
needs "Beal/beal_cone_limit.ml";;
needs "Beal/beal_cone_projection.ml";;
needs "Beal/beal_cone_concentration.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ordinary prices.                                                          *)
(* ------------------------------------------------------------------------- *)

(* Evaluate ordinary price using any generating family                       *)
let BEAL_CONE_COSTS_ORD_EQ = prove
 (`!(L:beal_pm) X b t.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body_gen L X b t
        ==> beal_cone_body_ord L X b =
            rh_flex_price_real (beal_cone_pm_price L) (beal_cone_fam_lay t)
              (beal_cone_fam_total (beal_cone_pm_ring L) X t)`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_ORD_EQ);;

let BEAL_CONE_COSTS_ORD_PI = prove
 (`!(L:beal_pm) (J:C->bool) X b.
        beal_cone_price_model L /\ FINITE J /\
        (!i. i IN J ==> FINITE (X i) /\ ~(X i = {})) /\
        (!i. i IN J ==> beal_cone_body L (X i) (b i)) /\
        (!i. i IN J ==> beal_cone_body_sep L (X i) (b i))
        ==> beal_cone_body_ord L (ixpi J X)
              (beal_cone_body_sum L (ixpi J X) J
                 (\i. beal_cone_body_comap L (X i) (ixpi J X) (b i)
                        (\x. ixapp J x i))) =
            sum J (\i. beal_cone_body_ord L (X i) (b i))`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_ORD_PI);;

(* ------------------------------------------------------------------------- *)
(* Cone prices: the limit, translation, drift.                               *)
(* ------------------------------------------------------------------------- *)

(* Rear formula and existence of limit, in any product presentation          *)
let BEAL_CONE_COSTS_TENDSTO_COST = prove
 (`!(L:beal_pm) X b R.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body_sep L X b
        ==> ((\r. beal_cone_body_ord L X (beal_cone_body_backed L X b R r) -
                  r * beal_cone_rows_base R)
             ---> beal_cone_body_cost L X b (beal_cone_rows_env R))
            at_posinfinity`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_TENDSTO_COST);;

let BEAL_CONE_COSTS_COST_SHIFT = prove
 (`!(L:beal_pm) X b A a.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_env_carrier A = X /\
        beal_cone_body_sep L X b
        ==> beal_cone_body_cost L X (beal_cone_body_shift L X b a) A =
            beal_cone_body_cost L X b A + beal_cone_env_drift A a`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_COST_SHIFT);;

(* L occurs in the hypothesis only: some price model must exist              *)
let BEAL_CONE_COSTS_DRIFT = prove
 (`!(L:beal_pm) R a.
        beal_cone_price_model L /\
        FINITE (beal_cone_rows_carrier R) /\
        ~(beal_cone_rows_carrier R = {}) /\ beal_cone_rows R
        ==> beal_cone_env_drift (beal_cone_rows_env R) a =
            beal_cone_rows_drift R a`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_DRIFT);;

let BEAL_CONE_COSTS_DRIFT_MIX = prove
 (`!A s t a p.
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {})
        ==> beal_cone_env_drift A (s % a + t % p) =
            s * beal_cone_env_drift A a + t * beal_cone_env_drift A p`,
  REWRITE_TAC[BEAL_CONE_PROOF_DRIFT_MIX]);;

let BEAL_CONE_COSTS_COST_TAP_ZERO = prove
 (`!(L:beal_pm) X A.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_env_carrier A = X
        ==> beal_cone_body_cost L X
              (beal_cone_body_tap L X (vec 0) (\x:idx. x)) A = &0`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_COST_TAP_ZERO);;

(* ------------------------------------------------------------------------- *)
(* Cone prices: isomorphisms, products, atoms.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_COSTS_COST_ISO = prove
 (`!(L:beal_pm) X Y A B e b.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        ~(X = {}) /\ ~(Y = {}) /\
        beal_cone_env_carrier A = X /\ beal_cone_env_carrier B = Y /\
        beal_cone_body L Y b /\
        beal_cone_env_is_iso A B e /\ beal_cone_body_sep L Y b
        ==> beal_cone_body_cost L X (beal_cone_body_comap L Y X b e) A =
            beal_cone_body_cost L Y b B`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_COST_ISO);;

let BEAL_CONE_COSTS_COST_PROD = prove
 (`!(L:beal_pm) X Y b c A B.
        beal_cone_price_model L /\ FINITE X /\ FINITE Y /\
        ~(X = {}) /\ ~(Y = {}) /\
        beal_cone_body L X b /\ beal_cone_body L Y c /\
        beal_cone_env_carrier A = X /\ beal_cone_env_carrier B = Y /\
        beal_cone_body_sep L X b /\ beal_cone_body_sep L Y c
        ==> beal_cone_body_cost L (ixprod X Y)
              (beal_cone_body_add L (ixprod X Y)
                 (beal_cone_body_comap L X (ixprod X Y) b ixfst)
                 (beal_cone_body_comap L Y (ixprod X Y) c ixsnd))
              (beal_cone_env_prod A B) =
            beal_cone_body_cost L X b A + beal_cone_body_cost L Y c B`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_COST_PROD);;

let BEAL_CONE_COSTS_COST_PI = prove
 (`!(L:beal_pm) K X b A.
        beal_cone_price_model L /\ FINITE K /\
        (!i. i IN K ==> FINITE (X i) /\ ~(X i = {})) /\
        (!i. i IN K ==> beal_cone_body L (X i) (b i)) /\
        (!i. i IN K ==> beal_cone_env_carrier (A i) = X i) /\
        (!i. i IN K ==> beal_cone_body_sep L (X i) (b i))
        ==> beal_cone_body_cost L (ixpi K X)
              (beal_cone_body_sum L (ixpi K X) K
                 (\i. beal_cone_body_comap L (X i) (ixpi K X) (b i)
                        (\x. ixapp K x i)))
              (beal_cone_env_pi K A) =
            sum K (\i. beal_cone_body_cost L (X i) (b i) (A i))`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_COST_PI);;

let BEAL_CONE_COSTS_COST_ATOM = prove
 (`!(L:beal_pm) X si S.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        FINITE S /\ ~(S = {})
        ==> beal_cone_body_cost L X
              (beal_cone_body_taps L X S (\x:idx. x))
              (beal_cone_env_atom si X) =
            beal_cone_sector_w si S * lib_rlog(&(CARD X))`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_COST_ATOM);;

(* ------------------------------------------------------------------------- *)
(* Cone prices: copying taps.                                                *)
(* ------------------------------------------------------------------------- *)

(* Cost of copying, cross entropy form                                       *)
let BEAL_CONE_COSTS_COST_TAPS_LE = prove
 (`!(L:beal_pm) X b A si S (f:idx->B) tt c.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_env_carrier A = X /\ FINITE S /\
        beal_cone_body_sep L X b /\ beal_cone_env_typed A si f /\
        ~(S = {}) /\
        beal_cone_body_add L X b (beal_cone_body_taps L X S f) SUBSET b /\
        FINITE tt /\
        (!y. FINITE y /\ y SUBSET IMAGE f X
             ==> sum y (\z. exp(--(c z))) <= &1)
        ==> beal_cone_body_cost L X
              (beal_cone_body_add L X b (beal_cone_body_taps L X tt f)) A <=
            beal_cone_body_cost L X b A +
            (beal_cone_sector_w si (S UNION tt) - beal_cone_sector_w si S) *
            (sum X (\x. c (f x)) / &(CARD X))`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_COST_TAPS_LE);;

(* Copies that don't increase support in sector directions are free          *)
let BEAL_CONE_COSTS_COST_TAPS_EQ = prove
 (`!(L:beal_pm) X b A si S (f:idx->B) tt.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\ beal_cone_env_carrier A = X /\ FINITE S /\
        beal_cone_body_sep L X b /\ beal_cone_env_typed A si f /\
        ~(S = {}) /\
        beal_cone_body_add L X b (beal_cone_body_taps L X S f) SUBSET b /\
        FINITE tt /\
        (!s a. s IN beal_cone_sector_set si /\ a IN tt
               ==> beal_cone_temp s a <= beal_cone_top_temp S s)
        ==> beal_cone_body_cost L X
              (beal_cone_body_add L X b (beal_cone_body_taps L X tt f)) A =
            beal_cone_body_cost L X b A`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_COST_TAPS_EQ);;

(* Sufficiently cold taps of the assignment are free, uniformly through      *)
(* additions and well-typed substitutions                                    *)
let BEAL_CONE_COSTS_FREE_LOW = prove
 (`!(L:beal_pm) X b si.
        beal_cone_price_model L /\ FINITE X /\
        beal_cone_body L X b /\ beal_cone_body_sep L X b
        ==> ?h. !Y A f c tt.
                FINITE Y /\ ~(Y = {}) /\ beal_cone_env_carrier A = Y /\
                (!y. y IN Y ==> f y IN X) /\
                beal_cone_env_typed A si f /\ beal_cone_body L Y c /\
                beal_cone_body_sep L Y
                  (beal_cone_body_add L Y c (beal_cone_body_comap L X Y b f)) /\
                FINITE tt /\
                (!a s. a IN tt /\ s IN beal_cone_sector_set si
                       ==> beal_cone_temp s a <= h)
                ==> beal_cone_body_cost L Y
                      (beal_cone_body_add L Y
                         (beal_cone_body_add L Y c
                            (beal_cone_body_comap L X Y b f))
                         (beal_cone_body_taps L Y tt f)) A =
                    beal_cone_body_cost L Y
                      (beal_cone_body_add L Y c
                         (beal_cone_body_comap L X Y b f)) A`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_FREE_LOW);;

(* ------------------------------------------------------------------------- *)
(* Convexity along slides.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_COSTS_COST_SLIDE = prove
 (`!(L:beal_pm) X t b0 b1 bm A.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_env_carrier A = X /\
        beal_cone_body_slide L t X b0 b1 bm /\ &0 <= t /\ t <= &1 /\
        beal_cone_body_sep L X b0 /\ beal_cone_body_sep L X b1 /\
        beal_cone_body_sep L X bm
        ==> beal_cone_body_cost L X bm A <=
            (&1 - t) * beal_cone_body_cost L X b0 A +
            t * beal_cone_body_cost L X b1 A`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_COST_SLIDE);;

(* Ordinary stage convexity                                                  *)
let BEAL_CONE_COSTS_ORD_SLIDE = prove
 (`!(L:beal_pm) X t b0 b1 bm.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body_slide L t X b0 b1 bm /\ &0 <= t /\ t <= &1 /\
        beal_cone_body_sep L X b0 /\ beal_cone_body_sep L X b1 /\
        beal_cone_body_sep L X bm
        ==> beal_cone_body_ord L X bm <=
            (&1 - t) * beal_cone_body_ord L X b0 +
            t * beal_cone_body_ord L X b1`,
  ASM_SMT_TAC[BEAL_CONE_PROOF_SLIDE_ORD]);;

(* ------------------------------------------------------------------------- *)
(* Wires.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* Send a leg from its controlling tap; weighted wire cost                   *)
let BEAL_CONE_COSTS_WIRE = prove
 (`!(L:beal_pm) X (J:C->bool) M f (v:idx->B) s a p.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        beal_cone_leg L X M /\ beal_cone_leg_gen L X M J f /\
        (!x x' i. x IN X /\ x' IN X /\ v x = v x' /\ i IN J
                  ==> f i x = f i x') /\
        (!i x. i IN J /\ x IN X
               ==> beal_cone_pm_av L (f i x) <= exp(--(s i))) /\
        ~(a = p)
        ==> beal_cone_body_frame_le L X
              (beal_cone_body_add L X (beal_cone_body_tap L X a v)
                                      (beal_cone_leg_at_site L X M p))
              (beal_cone_body_tap L X a v)
              (dist(a,p) *
               lib_rlog(sum J (\i. exp(--(s i) / dist(a,p)))))`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_WIRE);;

(* Discounted inclusion of legs                                              *)
let BEAL_CONE_COSTS_LEG_DISCOUNT = prove
 (`!(L:beal_pm) X M N a u.
        beal_cone_price_model L /\
        beal_cone_leg L X M /\ beal_cone_leg L X N /\
        u IN ring_carrier (beal_cone_pm_ring L) /\
        ~(u = ring_0 (beal_cone_pm_ring L)) /\
        (!f. f IN M ==> (\x. ring_mul (beal_cone_pm_ring L) u (f x)) IN N)
        ==> beal_cone_body_frame_le L X
              (beal_cone_leg_at_site L X M a) (beal_cone_leg_at_site L X N a)
              (--(lib_rlog(beal_cone_pm_av L u)))`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_LEG_DISCOUNT);;

(* ------------------------------------------------------------------------- *)
(* Batches, concentration.                                                   *)
(* ------------------------------------------------------------------------- *)

(* Projection of a power to a subset of assignment words (with backs)        *)
let BEAL_CONE_COSTS_ORD_BATCH_LE = prove
 (`!(L:beal_pm) X b R r n s.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        s SUBSET ixpow X n /\ ~(s = {})
        ==> beal_cone_body_ord L s
              (beal_cone_body_batch L X (beal_cone_body_backed L X b R r) n s) <=
            &n * beal_cone_body_ord L X (beal_cone_body_backed L X b R r)`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_ORD_BATCH_LE);;

(* Empirical concentration: some power projection retains all but eps per    *)
(* copy, while nonnegative assignment payoffs on every retained word total   *)
(* at most n (1 + eps) mean                                                  *)
let BEAL_CONE_COSTS_CONCENTRATION = prove
 (`!(L:beal_pm) X b R eps.
        beal_cone_price_model L /\ FINITE X /\ ~(X = {}) /\
        beal_cone_body L X b /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\
        beal_cone_body_sep L X b /\ &0 < eps
        ==> eventually
             (\r. ?n s.
                    0 < n /\ s SUBSET ixpow X n /\ ~(s = {}) /\
                    &n * (beal_cone_body_ord L X
                            (beal_cone_body_backed L X b R r) - eps) <=
                    beal_cone_body_ord L s
                      (beal_cone_body_batch L X
                         (beal_cone_body_backed L X b R r) n s) /\
                    !w f. w IN s /\ (!x. x IN X ==> &0 <= f x)
                          ==> sum {i | i < n}
                                (\i. f (ixapp {i | i < n} w i)) <=
                              &n * (&1 + eps) * (sum X f / &(CARD X)))
             at_posinfinity`,
  MATCH_ACCEPT_TAC BEAL_CONE_PROOF_CONCENTRATION);;

type_invention_error := false;;
