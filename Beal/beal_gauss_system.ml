(* ========================================================================= *)
(* Gauss systems. The Gauss arena (an ambient field with generic variables   *)
(* indexed by a value and a label), the evaluation of polynomials at the     *)
(* generic variables, Gauss systems (an arena, one cold price and a thermal  *)
(* law of prices over every finite place and temperature) and simultaneous   *)
(* zooms.                                                                    *)
(*                                                                           *)
(*   :beal_arena                     the type of arenas, with validity       *)
(*                                   beal_gauss_arena ka kb a                *)
(*   beal_gauss_arena_emb a, _var a  the embedding of the base field and the *)
(*                                   generic variables                       *)
(*   beal_gauss_arena_scale a g      the arena with the values of the        *)
(*                                   variables scaled by g                   *)
(*   beal_gauss_arena_num nu         distinct labels for the variables of nu *)
(*   beal_gauss_arena_x nu a w j     the generic variable with the value w j *)
(*                                   and the label of j                      *)
(*   beal_gauss_arena_eval ka kb nu a w                                      *)
(*                                   the evaluation of polynomials at these  *)
(*                                   variables                               *)
(*   beal_gauss_arena_generic a p    for the price p the variable of value r *)
(*                                   has the absolute value exp(-r)          *)
(*   :beal_gsys                      the type of systems, with validity      *)
(*                                   beal_gauss_system k ka i S              *)
(*   beal_gauss_system_arena S, _cold S, _omega S, _lab S, _mean S           *)
(*                                   the components of a system              *)
(*   beal_gauss_system_ring S        the arena field: the ring of the cold   *)
(*                                   price                                   *)
(*   :beal_gzoom                     the type of zooms, with validity        *)
(*                                   beal_gauss_zoom k S Q                   *)
(*   beal_gauss_zoom_u Q, _b Q, _t Q, _cold Q, _z Q, _pr Q, _mean Q          *)
(*                                   the components of a zoom                *)
(* The conditions of beal_gauss_system and beal_gauss_zoom are theorems      *)
(* (projections): BEAL_GAUSS_SYSTEM_CHAR_ZERO, _AV_BASE, _GENERIC_LAB and    *)
(* others; BEAL_GAUSS_ZOOM_B_POS, _TENDSTO_B, _T_POS, _TENDSTO_T,            *)
(* _CALM_COLD, _FATOU and others.                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Fields: the number field is k:K ring, the base field ka:A ring, the     *)
(*   arena field kb:B ring; i:K->A with ring_homomorphism (k,ka) i. A price  *)
(*   on the arena field is p:beal_pmb (Beal/beal_cone_price_model.ml).       *)
(* - An arena is the pair a = (emb,var) : beal_arena with the validity       *)
(*   predicate beal_gauss_arena ka kb a (both rings are fields, emb is a     *)
(*   ring homomorphism, the variables are in the carrier). The abbreviation  *)
(*   is not called beal_garena: that is the type of the arena field of the   *)
(*   existence proof (Beal/beal_gauss_extend.ml).                            *)
(* - Variables and polynomials: Beal/beal_gauss_integral.ml. The variables   *)
(*   are a set nu:V->bool (FINITE nu where it is needed, that is for the     *)
(*   injectivity of beal_gauss_arena_num); the weights are w:V->real.        *)
(*   beal_gauss_arena_num nu, an injection of nu into the natural numbers,   *)
(*   is chosen by @ (BEAL_GAUSS_ARENA_NUM). beal_gauss_arena_eval ka kb nu   *)
(*   a w is poly_extend (ka,kb) emb (x w): a ring homomorphism on            *)
(*   poly_ring ka nu (BEAL_GAUSS_ARENA_EVAL). Argument order: the fields,    *)
(*   then the carrier nu, then the other arguments.                          *)
(* - A system is the tuple S = (arena,cold,Omega,lab,mean) : beal_gsys with  *)
(*   type variables K, A, B and W: the arena field has the type variable B   *)
(*   and is the ring of the cold price, beal_gauss_system_ring S; every      *)
(*   laboratory price has the same ring. The sample spaces Omega v t are     *)
(*   sets of the type variable W; lab and mean take v and t explicitly. A    *)
(*   finite place is v IN tr_arith_fin_place k (a prime ideal,               *)
(*   Tensor/tr_arith_place_defs.ml) and the predicate constrains the data at *)
(*   the finite places only. The absolute value of v at the temperature t is *)
(*   tr_arith_fin_place_abv k v x rpow t, the trivial absolute value is      *)
(*   rh_triv_av ka, a mean on Omega v t is beal_mean                         *)
(*   (Beal/beal_mean_basic.ml).                                              *)
(* - A zoom is the tuple Q = (U,b,t,cold,Z,pr,mean) : beal_gzoom with type   *)
(*   variables J (the index type) and ZT (the thermal sample spaces          *)
(*   Z v kappa are sets of ZT). U is an ultrafilter (lib_ultrafilter); that  *)
(*   b tends to infinity along U is lib_tendsto b U sequentially; the limits *)
(*   at 0 from the right are along atreal (&0) within {r | &0 < r};          *)
(*   convergence is --->.                                                    *)
(* - BEAL_GAUSS_ARENA_SCALE_EMB, _SCALE_VAR, _SCALE_X, _SCALE_EVAL hold by   *)
(*   unfolding; in _SCALE_X and _SCALE_EVAL the scaled weights are           *)
(*   \j. g * w j.                                                            *)
(* - BEAL_GAUSS_ARENA_EVAL_C needs c in the carrier; _EVAL_X holds for every *)
(*   j. BEAL_GAUSS_ARENA_GENERIC_SCALE has the hypothesis &0 < g.            *)
(* - The typing of the operations: BEAL_GAUSS_ARENA_SCALE, _ARENA_NUM,       *)
(*   _ARENA_X, _ARENA_EVAL.                                                  *)
(* Inputs: Beal/beal_gauss_price_at.ml (beal_cone_pm_scale),                 *)
(* Beal/beal_mean_basic.ml (beal_mean, beal_mean_bdd),                       *)
(* Tensor/tr_arith_place_defs.ml and Tensor/lib_nets.ml through the prelude. *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 54 of the 59 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_price_at.ml";;
needs "Beal/beal_mean_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Arenas: the pair (emb,var).                                               *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_arena",`:(A->B)#(real->num->B)`);;

let beal_gauss_arena_emb = new_definition
 `beal_gauss_arena_emb (a:beal_arena) = FST a`;;

let beal_gauss_arena_var = new_definition
 `beal_gauss_arena_var (a:beal_arena) = SND a`;;

(* The validity of an arena: two fields, emb a homomorphism, var typed *)
let beal_gauss_arena = new_definition
 `beal_gauss_arena (ka:A ring) (kb:B ring) (a:beal_arena) <=>
    field ka /\ field kb /\
    ring_homomorphism (ka,kb) (beal_gauss_arena_emb a) /\
    (!r n. beal_gauss_arena_var a r n IN ring_carrier kb)`;;

let beal_gauss_arena_scale = new_definition
 `beal_gauss_arena_scale (a:beal_arena) (g:real) =
    (beal_gauss_arena_emb a,(\r. beal_gauss_arena_var a (g * r)))`;;

(* Typing of beal_gauss_arena_scale *)
let BEAL_GAUSS_ARENA_SCALE = prove
 (`!(ka:A ring) (kb:B ring) a g.
        beal_gauss_arena ka kb a
        ==> beal_gauss_arena ka kb (beal_gauss_arena_scale a g)`,
  SIMP_TAC[beal_gauss_arena; beal_gauss_arena_scale; beal_gauss_arena_emb;
           beal_gauss_arena_var]);;

let BEAL_GAUSS_ARENA_SCALE_EMB = prove
 (`!(a:beal_arena) g.
        beal_gauss_arena_emb (beal_gauss_arena_scale a g) =
        beal_gauss_arena_emb a`,
  REWRITE_TAC[beal_gauss_arena_scale; beal_gauss_arena_emb]);;

let BEAL_GAUSS_ARENA_SCALE_VAR = prove
 (`!(a:beal_arena) g r n.
        beal_gauss_arena_var (beal_gauss_arena_scale a g) r n =
        beal_gauss_arena_var a (g * r) n`,
  REWRITE_TAC[beal_gauss_arena_scale; beal_gauss_arena_var]);;

(* Distinct labels for a finite set of variables, chosen *)
let beal_gauss_arena_num = new_definition
 `beal_gauss_arena_num (nu:V->bool) =
    @f:V->num. !x y. x IN nu /\ y IN nu /\ f x = f y ==> x = y`;;

(* beal_gauss_arena_num is injective on a finite set *)
let BEAL_GAUSS_ARENA_NUM = prove
 (`!(nu:V->bool) x y.
        FINITE nu /\ x IN nu /\ y IN nu /\
        beal_gauss_arena_num nu x = beal_gauss_arena_num nu y
        ==> x = y`,
  ASM_SMT_TAC[beal_gauss_arena_num; FINITE_IMP_COUNTABLE; COUNTABLE; ge_c;
    le_c]);;

let beal_gauss_arena_x = new_definition
 `beal_gauss_arena_x (nu:V->bool) (a:beal_arena) (w:V->real) (j:V) =
    beal_gauss_arena_var a (w j) (beal_gauss_arena_num nu j)`;;

(* Typing of beal_gauss_arena_x *)
let BEAL_GAUSS_ARENA_X = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) a w j.
        beal_gauss_arena ka kb a
        ==> beal_gauss_arena_x nu a w j IN ring_carrier kb`,
  SIMP_TAC[beal_gauss_arena; beal_gauss_arena_x]);;

let beal_gauss_arena_eval = new_definition
 `beal_gauss_arena_eval (ka:A ring) (kb:B ring) (nu:V->bool) (a:beal_arena)
                        (w:V->real) =
    poly_extend (ka,kb) (beal_gauss_arena_emb a) (beal_gauss_arena_x nu a w)`;;

(* beal_gauss_arena_eval is a ring homomorphism of the polynomial ring *)
let BEAL_GAUSS_ARENA_EVAL = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) a w.
        beal_gauss_arena ka kb a
        ==> ring_homomorphism (poly_ring ka nu,kb)
                              (beal_gauss_arena_eval ka kb nu a w)`,
  ASM_SMT_TAC[beal_gauss_arena_eval; RING_HOMOMORPHISM_POLY_EXTEND;
    beal_gauss_arena; BEAL_GAUSS_ARENA_X]);;

let BEAL_GAUSS_ARENA_SCALE_X = prove
 (`!(nu:V->bool) (a:beal_arena) g w.
        beal_gauss_arena_x nu (beal_gauss_arena_scale a g) w =
        beal_gauss_arena_x nu a (\j. g * w j)`,
  REWRITE_TAC[FUN_EQ_THM; beal_gauss_arena_x; BEAL_GAUSS_ARENA_SCALE_VAR]);;

let BEAL_GAUSS_ARENA_SCALE_EVAL = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) a g w.
        beal_gauss_arena_eval ka kb nu (beal_gauss_arena_scale a g) w =
        beal_gauss_arena_eval ka kb nu a (\j. g * w j)`,
  REWRITE_TAC[beal_gauss_arena_eval; BEAL_GAUSS_ARENA_SCALE_X;
              BEAL_GAUSS_ARENA_SCALE_EMB]);;

let BEAL_GAUSS_ARENA_EVAL_C = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) a w c.
        beal_gauss_arena ka kb a /\ c IN ring_carrier ka
        ==> beal_gauss_arena_eval ka kb nu a w (poly_const ka c) =
            beal_gauss_arena_emb a c`,
  ASM_SIMP_TAC[beal_gauss_arena; beal_gauss_arena_eval; POLY_EXTEND_CONST]);;

let BEAL_GAUSS_ARENA_EVAL_X = prove
 (`!(ka:A ring) (kb:B ring) (nu:V->bool) a w j.
        beal_gauss_arena ka kb a
        ==> beal_gauss_arena_eval ka kb nu a w (poly_var ka j) =
            beal_gauss_arena_x nu a w j`,
  ASM_SMT_TAC[beal_gauss_arena_eval; POLY_EXTEND_VAR; beal_gauss_arena;
    BEAL_GAUSS_ARENA_X]);;

let beal_gauss_arena_generic = new_definition
 `beal_gauss_arena_generic (a:beal_arena) (p:beal_pmb) <=>
    !r n. beal_cone_pm_av p (beal_gauss_arena_var a r n) = exp (--r)`;;

let BEAL_GAUSS_ARENA_GENERIC_AV_X = prove
 (`!(nu:V->bool) (a:beal_arena) (p:beal_pmb) w j.
        beal_gauss_arena_generic a p
        ==> beal_cone_pm_av p (beal_gauss_arena_x nu a w j) = exp (--(w j))`,
  SIMP_TAC[beal_gauss_arena_generic; beal_gauss_arena_x]);;

let BEAL_GAUSS_ARENA_GENERIC_SCALE = prove
 (`!(a:beal_arena) (p:beal_pmb) g.
        beal_gauss_arena_generic a p /\ &0 < g
        ==> beal_gauss_arena_generic (beal_gauss_arena_scale a g)
                                     (beal_cone_pm_scale p g)`,
  REWRITE_TAC[beal_gauss_arena_generic; BEAL_GAUSS_ARENA_SCALE_VAR;
              BEAL_CONE_PM_SCALE_AV] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rpow; REAL_EXP_POS_LT; LOG_EXP] THEN
  AP_TERM_TAC THEN UNDISCH_TAC `&0 < g` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Gauss systems: the tuple (arena,cold,Omega,lab,mean).                     *)
(* Type variables: K the number field, A the base field, B the arena field,  *)
(* W the type of the samples (Omega v t is a set of W).                      *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_gsys",
 `:beal_arena#beal_pmb#((K->bool)->real->W->bool)#
   ((K->bool)->real->W->beal_pmb)#((K->bool)->real->(W->real)->real)`);;

let beal_gauss_system_arena = new_definition
 `beal_gauss_system_arena (S:beal_gsys) = FST S`;;

let beal_gauss_system_cold = new_definition
 `beal_gauss_system_cold (S:beal_gsys) = FST(SND S)`;;

let beal_gauss_system_omega = new_definition
 `beal_gauss_system_omega (S:beal_gsys) = FST(SND(SND S))`;;

let beal_gauss_system_lab = new_definition
 `beal_gauss_system_lab (S:beal_gsys) = FST(SND(SND(SND S)))`;;

let beal_gauss_system_mean = new_definition
 `beal_gauss_system_mean (S:beal_gsys) = SND(SND(SND(SND S)))`;;

(* The arena field: the ring of the cold price *)
let beal_gauss_system_ring = new_definition
 `beal_gauss_system_ring (S:beal_gsys) =
    beal_cone_pm_ring (beal_gauss_system_cold S)`;;

let beal_gauss_system = new_definition
 `beal_gauss_system (k:K ring) (ka:A ring) (i:K->A) (S:beal_gsys) <=>
    number_field k /\ field ka /\ ring_homomorphism (k,ka) i /\
    beal_cone_price_model (beal_gauss_system_cold S) /\
    ring_char (beal_gauss_system_ring S) = 0 /\
    beal_gauss_arena ka (beal_gauss_system_ring S)
                     (beal_gauss_system_arena S) /\
    (!v t s. v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
             ==> beal_cone_price_model (beal_gauss_system_lab S v t s) /\
                 beal_cone_pm_ring (beal_gauss_system_lab S v t s) =
                 beal_gauss_system_ring S) /\
    (!v t. v IN tr_arith_fin_place k
           ==> beal_mean (beal_gauss_system_omega S v t)
                         (beal_gauss_system_mean S v t)) /\
    (!x. x IN ring_carrier ka
         ==> beal_cone_pm_av (beal_gauss_system_cold S)
               (beal_gauss_arena_emb (beal_gauss_system_arena S) x) =
             rh_triv_av ka x) /\
    (!v t s x. v IN tr_arith_fin_place k /\ &0 < t /\
               s IN beal_gauss_system_omega S v t /\ x IN ring_carrier k
               ==> beal_cone_pm_av (beal_gauss_system_lab S v t s)
                     (beal_gauss_arena_emb (beal_gauss_system_arena S) (i x)) =
                   tr_arith_fin_place_abv k v x rpow t) /\
    beal_gauss_arena_generic (beal_gauss_system_arena S)
                             (beal_gauss_system_cold S) /\
    (!v t s. v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
             ==> beal_gauss_arena_generic (beal_gauss_system_arena S)
                                          (beal_gauss_system_lab S v t s))`;;

(* The conditions of a system, as projections.                               *)

let BEAL_GAUSS_SYSTEM_NUMBER_FIELD = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys).
        beal_gauss_system k ka i S ==> number_field k`,
  SIMP_TAC[beal_gauss_system]);;

(* The base field and the homomorphism i *)
let BEAL_GAUSS_SYSTEM_BASE = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys).
        beal_gauss_system k ka i S
        ==> field ka /\ ring_homomorphism (k,ka) i`,
  SIMP_TAC[beal_gauss_system]);;

(* The cold price is a price model *)
let BEAL_GAUSS_SYSTEM_COLD = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys).
        beal_gauss_system k ka i S
        ==> beal_cone_price_model (beal_gauss_system_cold S)`,
  SIMP_TAC[beal_gauss_system]);;

let BEAL_GAUSS_SYSTEM_CHAR_ZERO = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys).
        beal_gauss_system k ka i S
        ==> ring_char (beal_gauss_system_ring S) = 0`,
  SIMP_TAC[beal_gauss_system]);;

(* The arena is an arena of the base field and the arena field *)
let BEAL_GAUSS_SYSTEM_ARENA = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys).
        beal_gauss_system k ka i S
        ==> beal_gauss_arena ka (beal_gauss_system_ring S)
                             (beal_gauss_system_arena S)`,
  SIMP_TAC[beal_gauss_system]);;

(* The laboratory prices are price models on the arena field *)
let BEAL_GAUSS_SYSTEM_LAB = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) v t s.
        beal_gauss_system k ka i S /\
        v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
        ==> beal_cone_price_model (beal_gauss_system_lab S v t s) /\
            beal_cone_pm_ring (beal_gauss_system_lab S v t s) =
            beal_gauss_system_ring S`,
  SIMP_TAC[beal_gauss_system]);;

(* The means are means on the sample spaces *)
let BEAL_GAUSS_SYSTEM_MEAN = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) v t.
        beal_gauss_system k ka i S /\ v IN tr_arith_fin_place k
        ==> beal_mean (beal_gauss_system_omega S v t)
                      (beal_gauss_system_mean S v t)`,
  SIMP_TAC[beal_gauss_system]);;

let BEAL_GAUSS_SYSTEM_AV_BASE = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) v t s x.
        beal_gauss_system k ka i S /\
        v IN tr_arith_fin_place k /\ &0 < t /\
        s IN beal_gauss_system_omega S v t /\ x IN ring_carrier k
        ==> beal_cone_pm_av (beal_gauss_system_lab S v t s)
              (beal_gauss_arena_emb (beal_gauss_system_arena S) (i x)) =
            tr_arith_fin_place_abv k v x rpow t`,
  SIMP_TAC[beal_gauss_system]);;

let BEAL_GAUSS_SYSTEM_GENERIC_LAB = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) v t s.
        beal_gauss_system k ka i S /\
        v IN tr_arith_fin_place k /\ s IN beal_gauss_system_omega S v t
        ==> beal_gauss_arena_generic (beal_gauss_system_arena S)
                                     (beal_gauss_system_lab S v t s)`,
  SIMP_TAC[beal_gauss_system]);;

(* ------------------------------------------------------------------------- *)
(* Zooms: the tuple (U,b,t,cold,Z,pr,mean).                                  *)
(* Type variables: J the index type, ZT the type of the thermal samples      *)
(* (Z v kappa is a set of ZT); K and W as for the system.                    *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_gzoom",
 `:(J)net#(J->num)#(J->real)#((K->bool)->J->W)#
   ((K->bool)->real->ZT->bool)#((K->bool)->real->ZT->J->W)#
   ((K->bool)->real->(ZT->real)->real)`);;

let beal_gauss_zoom_u = new_definition
 `beal_gauss_zoom_u (Q:beal_gzoom) = FST Q`;;

let beal_gauss_zoom_b = new_definition
 `beal_gauss_zoom_b (Q:beal_gzoom) = FST(SND Q)`;;

let beal_gauss_zoom_t = new_definition
 `beal_gauss_zoom_t (Q:beal_gzoom) = FST(SND(SND Q))`;;

let beal_gauss_zoom_cold = new_definition
 `beal_gauss_zoom_cold (Q:beal_gzoom) = FST(SND(SND(SND Q)))`;;

let beal_gauss_zoom_z = new_definition
 `beal_gauss_zoom_z (Q:beal_gzoom) = FST(SND(SND(SND(SND Q))))`;;

let beal_gauss_zoom_pr = new_definition
 `beal_gauss_zoom_pr (Q:beal_gzoom) = FST(SND(SND(SND(SND(SND Q)))))`;;

let beal_gauss_zoom_mean = new_definition
 `beal_gauss_zoom_mean (Q:beal_gzoom) = SND(SND(SND(SND(SND(SND Q)))))`;;

let beal_gauss_zoom = new_definition
 `beal_gauss_zoom (k:K ring) (S:beal_gsys) (Q:beal_gzoom) <=>
    lib_ultrafilter (beal_gauss_zoom_u Q) /\
    (!j. 0 < beal_gauss_zoom_b Q j) /\
    lib_tendsto (beal_gauss_zoom_b Q) (beal_gauss_zoom_u Q) sequentially /\
    (!j. &0 < beal_gauss_zoom_t Q j) /\
    ((\j. &(beal_gauss_zoom_b Q j) * beal_gauss_zoom_t Q j) ---> &0)
    (beal_gauss_zoom_u Q) /\
    (!v j. v IN tr_arith_fin_place k
           ==> beal_gauss_zoom_cold Q v j IN
               beal_gauss_system_omega S v (beal_gauss_zoom_t Q j)) /\
    (!v f. v IN tr_arith_fin_place k /\
           (!n r. 0 < n /\ &0 < r
                  ==> beal_mean_bdd (beal_gauss_system_omega S v r) (f n r)) /\
           (!n r s. 0 < n /\ &0 < r /\ s IN beal_gauss_system_omega S v r
                    ==> &0 <= f n r s) /\
           (!n. 0 < n
                ==> ((\r. beal_gauss_system_mean S v r (f n r)) ---> &0)
                    (atreal (&0) within {r | &0 < r}))
           ==> ((\j. f (beal_gauss_zoom_b Q j) (beal_gauss_zoom_t Q j)
                       (beal_gauss_zoom_cold Q v j)) ---> &0)
               (beal_gauss_zoom_u Q)) /\
    (!v kappa z j.
           v IN tr_arith_fin_place k /\ z IN beal_gauss_zoom_z Q v kappa
           ==> beal_gauss_zoom_pr Q v kappa z j IN
               beal_gauss_system_omega S v
                 (kappa / &(beal_gauss_zoom_b Q j))) /\
    (!v kappa. v IN tr_arith_fin_place k
               ==> beal_mean (beal_gauss_zoom_z Q v kappa)
                             (beal_gauss_zoom_mean Q v kappa)) /\
    (!v kappa z f.
           v IN tr_arith_fin_place k /\ z IN beal_gauss_zoom_z Q v kappa /\
           (!n. 0 < n
                ==> beal_mean_bdd (beal_gauss_system_omega S v (kappa / &n))
                                  (f n)) /\
           (!n s. 0 < n /\ s IN beal_gauss_system_omega S v (kappa / &n)
                  ==> &0 <= f n s) /\
           ((\n. beal_gauss_system_mean S v (kappa / &n) (f n)) ---> &0)
           sequentially
           ==> ((\j. f (beal_gauss_zoom_b Q j)
                       (beal_gauss_zoom_pr Q v kappa z j)) ---> &0)
               (beal_gauss_zoom_u Q)) /\
    (!v kappa f g.
           v IN tr_arith_fin_place k /\
           (!j. beal_mean_bdd
                  (beal_gauss_system_omega S v
                     (kappa / &(beal_gauss_zoom_b Q j))) (f j)) /\
           (!j s. s IN beal_gauss_system_omega S v
                         (kappa / &(beal_gauss_zoom_b Q j))
                  ==> &0 <= f j s) /\
           beal_mean_bdd (beal_gauss_zoom_z Q v kappa) g /\
           (!z. z IN beal_gauss_zoom_z Q v kappa
                ==> !e. &0 < e
                        ==> eventually
                             (\j. g z <=
                                  f j (beal_gauss_zoom_pr Q v kappa z j) + e)
                             (beal_gauss_zoom_u Q))
           ==> !e. &0 < e
                   ==> eventually
                        (\j. beal_gauss_zoom_mean Q v kappa g <=
                             beal_gauss_system_mean S v
                               (kappa / &(beal_gauss_zoom_b Q j)) (f j) + e)
                        (beal_gauss_zoom_u Q))`;;

(* The conditions of a zoom, as projections.                                 *)

(* U is an ultrafilter *)
let BEAL_GAUSS_ZOOM_U = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom).
        beal_gauss_zoom k S Q ==> lib_ultrafilter (beal_gauss_zoom_u Q)`,
  SIMP_TAC[beal_gauss_zoom]);;

let BEAL_GAUSS_ZOOM_B_POS = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom) j.
        beal_gauss_zoom k S Q ==> 0 < beal_gauss_zoom_b Q j`,
  SIMP_TAC[beal_gauss_zoom]);;

let BEAL_GAUSS_ZOOM_TENDSTO_B = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom).
        beal_gauss_zoom k S Q
        ==> lib_tendsto (beal_gauss_zoom_b Q) (beal_gauss_zoom_u Q)
                        sequentially`,
  SIMP_TAC[beal_gauss_zoom]);;

let BEAL_GAUSS_ZOOM_T_POS = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom) j.
        beal_gauss_zoom k S Q ==> &0 < beal_gauss_zoom_t Q j`,
  SIMP_TAC[beal_gauss_zoom]);;

let BEAL_GAUSS_ZOOM_TENDSTO_T = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom).
        beal_gauss_zoom k S Q
        ==> ((\j. &(beal_gauss_zoom_b Q j) * beal_gauss_zoom_t Q j) ---> &0)
            (beal_gauss_zoom_u Q)`,
  SIMP_TAC[beal_gauss_zoom]);;

(* Typing of beal_gauss_zoom_cold *)
let BEAL_GAUSS_ZOOM_COLD = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom) v j.
        beal_gauss_zoom k S Q /\ v IN tr_arith_fin_place k
        ==> beal_gauss_zoom_cold Q v j IN
            beal_gauss_system_omega S v (beal_gauss_zoom_t Q j)`,
  SIMP_TAC[beal_gauss_zoom]);;

(* Simulating cold by vanishing temperatures *)
let BEAL_GAUSS_ZOOM_CALM_COLD = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom) v f.
        beal_gauss_zoom k S Q /\ v IN tr_arith_fin_place k /\
        (!n r. 0 < n /\ &0 < r
               ==> beal_mean_bdd (beal_gauss_system_omega S v r) (f n r)) /\
        (!n r s. 0 < n /\ &0 < r /\ s IN beal_gauss_system_omega S v r
                 ==> &0 <= f n r s) /\
        (!n. 0 < n
             ==> ((\r. beal_gauss_system_mean S v r (f n r)) ---> &0)
                 (atreal (&0) within {r | &0 < r}))
        ==> ((\j. f (beal_gauss_zoom_b Q j) (beal_gauss_zoom_t Q j)
                    (beal_gauss_zoom_cold Q v j)) ---> &0)
            (beal_gauss_zoom_u Q)`,
  ASM_SMT_TAC[beal_gauss_zoom]);;

(* Typing of beal_gauss_zoom_pr *)
let BEAL_GAUSS_ZOOM_PR = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom) v kappa z j.
        beal_gauss_zoom k S Q /\
        v IN tr_arith_fin_place k /\ z IN beal_gauss_zoom_z Q v kappa
        ==> beal_gauss_zoom_pr Q v kappa z j IN
            beal_gauss_system_omega S v (kappa / &(beal_gauss_zoom_b Q j))`,
  SIMP_TAC[beal_gauss_zoom]);;

(* Typing of beal_gauss_zoom_mean *)
let BEAL_GAUSS_ZOOM_MEAN = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom) v kappa.
        beal_gauss_zoom k S Q /\ v IN tr_arith_fin_place k
        ==> beal_mean (beal_gauss_zoom_z Q v kappa)
                      (beal_gauss_zoom_mean Q v kappa)`,
  SIMP_TAC[beal_gauss_zoom]);;

let BEAL_GAUSS_ZOOM_FATOU = prove
 (`!(k:K ring) (S:beal_gsys) (Q:beal_gzoom) v kappa f g.
        beal_gauss_zoom k S Q /\ v IN tr_arith_fin_place k /\
        (!j. beal_mean_bdd
               (beal_gauss_system_omega S v
                  (kappa / &(beal_gauss_zoom_b Q j))) (f j)) /\
        (!j s. s IN beal_gauss_system_omega S v
                      (kappa / &(beal_gauss_zoom_b Q j))
               ==> &0 <= f j s) /\
        beal_mean_bdd (beal_gauss_zoom_z Q v kappa) g /\
        (!z. z IN beal_gauss_zoom_z Q v kappa
             ==> !e. &0 < e
                     ==> eventually
                          (\j. g z <=
                               f j (beal_gauss_zoom_pr Q v kappa z j) + e)
                          (beal_gauss_zoom_u Q))
        ==> !e. &0 < e
                ==> eventually
                     (\j. beal_gauss_zoom_mean Q v kappa g <=
                          beal_gauss_system_mean S v
                            (kappa / &(beal_gauss_zoom_b Q j)) (f j) + e)
                     (beal_gauss_zoom_u Q)`,
  ASM_SMT_TAC[beal_gauss_zoom]);;

type_invention_error := false;;
