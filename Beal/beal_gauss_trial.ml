(* ========================================================================= *)
(* Gauss trials: an environment and a system of taps on the assignments, and *)
(* for each of finitely many sites a finite family of tensors of             *)
(* polynomials with integral coefficients, the constant 1 among them; the    *)
(* dilation of a trial, its dimension, the archimedean bound on a torus and  *)
(* the leg that a trial spans at a site over an arena.                       *)
(*                                                                           *)
(*   :beal_gtrial                  the type of trials, with validity         *)
(*                                 beal_gauss_trial k nu X tt                *)
(*   beal_gauss_trial_env tt, _tap tt, _s tt, _idx tt, _site tt, _coeff tt   *)
(*                                 the components                            *)
(*   beal_gauss_trial_carrier tt   the set X of the assignments of a trial   *)
(*   BEAL_GAUSS_TRIAL_ENV, _TAP, _FIN_S, _FIN_IDX, _SEP, _UNIT, _INTEGRAL    *)
(*                                 the conjuncts of the validity             *)
(*   beal_gauss_trial_scale tt g   the dilation                              *)
(*   beal_gauss_trial_dim tt       the dimension                             *)
(*   beal_gauss_trial_arch k ka nu J tt i radius M sn                        *)
(*                                 the archimedean bound                     *)
(*   beal_gauss_trial_leg ka nu tt a p w s                                   *)
(*                                 the leg at the site s                     *)
(*   BEAL_GAUSS_TRIAL_GEN_LEG      the generators of the leg                 *)
(* Further statements: BEAL_GAUSS_TRIAL_IDX_NONEMPTY; the typing             *)
(* BEAL_GAUSS_TRIAL_COEFF, BEAL_GAUSS_TRIAL_SCALE (with the components,      *)
(* BEAL_GAUSS_TRIAL_SCALE_CLAUSES), BEAL_GAUSS_TRIAL_LEG (it rests on        *)
(* BEAL_CONE_LEG_SPAN of Beal/beal_cone_leg.ml).                             *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A trial is called tt and the signs sn (T and sign are constants of      *)
(*   HOL).                                                                   *)
(* - A trial is the tuple tt = (env,tap,S,idx,site,coeff) : beal_gtrial over *)
(*   the type variable A, with the validity predicate beal_gauss_trial       *)
(*   k nu X tt. The variables nu and the assignments X are sets of idx       *)
(*   (every use has them finite, and beal_gauss_system_valid of              *)
(*   Beal/beal_gauss_valid.ml quantifies over all of them inside a           *)
(*   definition); S is a finite set of idx and idx s a family of finite sets *)
(*   of idx. env is a beal_env with carrier X, tap a (real^2)view with       *)
(*   carrier X (Tensor/rh_price_view_defs.ml). A trial knows its set X: it   *)
(*   is beal_gauss_trial_carrier tt, the carrier of the environment, so      *)
(*   beal_gauss_trial_dim, beal_gauss_trial_arch and beal_gauss_trial_leg    *)
(*   take no carrier argument.                                               *)
(* - beal_gauss_trial_coeff tt s i x is a polynomial in the variables nu     *)
(*   over k (Beal/beal_gauss_integral.ml); its typing follows from           *)
(*   BEAL_GAUSS_TRIAL_INTEGRAL (BEAL_GAUSS_TRIAL_COEFF).                     *)
(* - beal_gauss_trial_dim: the logarithm of a cardinal is                    *)
(*   lib_rlog (&(CARD _)) (0 at an empty set), and for X also 0 when X is    *)
(*   infinite.                                                               *)
(* - beal_gauss_trial_arch. The embedding is sg with ring_homomorphism       *)
(*   (ka,complex_ring) sg. The functions radius and M of the embeddings of k *)
(*   are functions on K->complex whose values at the elements of             *)
(*   complex_embeddings k matter (ANT/complex_embeddings.ml: ring            *)
(*   homomorphisms that are EXTENSIONAL on the carrier), so the composition  *)
(*   of sg with i is RESTRICTION (ring_carrier k) (\x. sg (i x)) (an         *)
(*   argument of an arbitrary function is normalized). The index set of the  *)
(*   sign copies is a set J:Q->bool of any type; the choice of an index at   *)
(*   every site is kk:idx->idx with kk s IN idx s on S; the expectations are *)
(*   sums divided by the cardinals (0 for an empty set; X and J are finite   *)
(*   in every use); the evaluation of a polynomial at complex numbers is     *)
(*   poly_extend (ka,complex_ring).                                          *)
(* - beal_gauss_trial_leg is beal_cone_leg_span over the price model p, of   *)
(*   the family i |-> (x |-> the value of coeff s i x in the arena a at w).  *)
(* - No finiteness of nu or X in the predicate beal_gauss_trial; the         *)
(*   statements carry FINITE nu where they need it. The typing of env and    *)
(*   tap is carrier = X.                                                     *)
(* Inputs: Beal/beal_cone_leg.ml, Beal/beal_cone_environment.ml,             *)
(* Beal/beal_gauss_system.ml, Beal/beal_gauss_integral.ml;                   *)
(* Tensor/rh_price_view_defs.ml and Tensor/lib_real_log.ml through the       *)
(* prelude. Arithmetic priority: real.                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_leg.ml";;
needs "Beal/beal_cone_environment.ml";;
needs "Beal/beal_gauss_system.ml";;
needs "Beal/beal_gauss_integral.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of trials: the tuple (env,tap,S,idx,site,coeff).                 *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_gtrial",
 `:beal_env#(real^2)view#(idx->bool)#(idx->idx->bool)#(idx->real^2)#
   (idx->idx->idx->(idx->num)->A)`);;

let beal_gauss_trial_env = new_definition
 `beal_gauss_trial_env (tt:beal_gtrial) = FST tt`;;

let beal_gauss_trial_tap = new_definition
 `beal_gauss_trial_tap (tt:beal_gtrial) = FST(SND tt)`;;

let beal_gauss_trial_s = new_definition
 `beal_gauss_trial_s (tt:beal_gtrial) = FST(SND(SND tt))`;;

let beal_gauss_trial_idx = new_definition
 `beal_gauss_trial_idx (tt:beal_gtrial) = FST(SND(SND(SND tt)))`;;

let beal_gauss_trial_site = new_definition
 `beal_gauss_trial_site (tt:beal_gtrial) = FST(SND(SND(SND(SND tt))))`;;

let beal_gauss_trial_coeff = new_definition
 `beal_gauss_trial_coeff (tt:beal_gtrial) = SND(SND(SND(SND(SND tt))))`;;

(* The set X of a trial: the carrier of its environment *)
let beal_gauss_trial_carrier = new_definition
 `beal_gauss_trial_carrier (tt:beal_gtrial) =
    beal_cone_env_carrier (beal_gauss_trial_env tt)`;;

let beal_gauss_trial = new_definition
 `beal_gauss_trial (k:A ring) (nu:idx->bool) (X:idx->bool)
                   (tt:beal_gtrial) <=>
    beal_cone_env_carrier (beal_gauss_trial_env tt) = X /\
    rh_view_carrier (beal_gauss_trial_tap tt) = X /\
    FINITE (beal_gauss_trial_s tt) /\
    (!s. s IN beal_gauss_trial_s tt ==> FINITE (beal_gauss_trial_idx tt s)) /\
    (!x y. x IN X /\ y IN X /\
           (!a. rh_view_rel (beal_gauss_trial_tap tt) a x y)
           ==> x = y) /\
    (!s. s IN beal_gauss_trial_s tt
         ==> ?i. i IN beal_gauss_trial_idx tt s /\
                 !x. x IN X ==> beal_gauss_trial_coeff tt s i x = poly_1 k) /\
    (!s i x. s IN beal_gauss_trial_s tt /\ i IN beal_gauss_trial_idx tt s /\
             x IN X
             ==> beal_gauss_trial_coeff tt s i x IN beal_gauss_int_poly k nu)`;;

(* The conjuncts of beal_gauss_trial, as projections.                        *)

(* Typing of the environment: its carrier is X *)
let BEAL_GAUSS_TRIAL_ENV = prove
 (`!(k:A ring) nu X (tt:beal_gtrial).
        beal_gauss_trial k nu X tt
        ==> beal_cone_env_carrier (beal_gauss_trial_env tt) = X`,
  SIMP_TAC[beal_gauss_trial]);;

(* The carrier of a trial is X *)
let BEAL_GAUSS_TRIAL_CARRIER = prove
 (`!(k:A ring) nu X (tt:beal_gtrial).
        beal_gauss_trial k nu X tt ==> beal_gauss_trial_carrier tt = X`,
  SIMP_TAC[beal_gauss_trial; beal_gauss_trial_carrier]);;

(* Typing of the taps: the carrier of the view is X *)
let BEAL_GAUSS_TRIAL_TAP = prove
 (`!(k:A ring) nu X (tt:beal_gtrial).
        beal_gauss_trial k nu X tt
        ==> rh_view_carrier (beal_gauss_trial_tap tt) = X`,
  SIMP_TAC[beal_gauss_trial]);;

let BEAL_GAUSS_TRIAL_FIN_S = prove
 (`!(k:A ring) nu X (tt:beal_gtrial).
        beal_gauss_trial k nu X tt ==> FINITE (beal_gauss_trial_s tt)`,
  SIMP_TAC[beal_gauss_trial]);;

let BEAL_GAUSS_TRIAL_FIN_IDX = prove
 (`!(k:A ring) nu X (tt:beal_gtrial) s.
        beal_gauss_trial k nu X tt /\ s IN beal_gauss_trial_s tt
        ==> FINITE (beal_gauss_trial_idx tt s)`,
  SIMP_TAC[beal_gauss_trial]);;

let BEAL_GAUSS_TRIAL_SEP = prove
 (`!(k:A ring) nu X (tt:beal_gtrial) x y.
        beal_gauss_trial k nu X tt /\ x IN X /\ y IN X /\
        (!a. rh_view_rel (beal_gauss_trial_tap tt) a x y)
        ==> x = y`,
  ASM_SMT_TAC[beal_gauss_trial]);;

let BEAL_GAUSS_TRIAL_UNIT = prove
 (`!(k:A ring) nu X (tt:beal_gtrial) s.
        beal_gauss_trial k nu X tt /\ s IN beal_gauss_trial_s tt
        ==> ?i. i IN beal_gauss_trial_idx tt s /\
                !x. x IN X ==> beal_gauss_trial_coeff tt s i x = poly_1 k`,
  SIMP_TAC[beal_gauss_trial]);;

let BEAL_GAUSS_TRIAL_INTEGRAL = prove
 (`!(k:A ring) nu X (tt:beal_gtrial) s i x.
        beal_gauss_trial k nu X tt /\
        s IN beal_gauss_trial_s tt /\ i IN beal_gauss_trial_idx tt s /\ x IN X
        ==> beal_gauss_trial_coeff tt s i x IN beal_gauss_int_poly k nu`,
  SIMP_TAC[beal_gauss_trial]);;

(* Typing of the coefficients: polynomials in the variables nu over k *)
let BEAL_GAUSS_TRIAL_COEFF = prove
 (`!(k:A ring) nu X (tt:beal_gtrial) s i x.
        beal_gauss_trial k nu X tt /\
        s IN beal_gauss_trial_s tt /\ i IN beal_gauss_trial_idx tt s /\ x IN X
        ==> beal_gauss_trial_coeff tt s i x IN ring_carrier (poly_ring k nu)`,
  ASM_SMT_TAC[BEAL_GAUSS_TRIAL_INTEGRAL; BEAL_GAUSS_MEM_INT_POLY]);;

let BEAL_GAUSS_TRIAL_IDX_NONEMPTY = prove
 (`!(k:A ring) nu X (tt:beal_gtrial) s.
        beal_gauss_trial k nu X tt /\ s IN beal_gauss_trial_s tt
        ==> ~(beal_gauss_trial_idx tt s = {})`,
  ASM_SMT_TAC[BEAL_GAUSS_TRIAL_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* Dilation, dimension, the archimedean bound.                               *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_trial_scale = new_definition
 `beal_gauss_trial_scale (tt:beal_gtrial) (g:real) =
    (beal_gauss_trial_env tt,
     rh_view_map (beal_gauss_trial_tap tt) (\a:real^2. g % a),
     beal_gauss_trial_s tt,
     beal_gauss_trial_idx tt,
     (\s. g % beal_gauss_trial_site tt s),
     beal_gauss_trial_coeff tt)`;;

(* The components of the dilation *)
let BEAL_GAUSS_TRIAL_SCALE_CLAUSES = prove
 (`(!(tt:beal_gtrial) g.
        beal_gauss_trial_env (beal_gauss_trial_scale tt g) =
        beal_gauss_trial_env tt) /\
   (!(tt:beal_gtrial) g.
        beal_gauss_trial_tap (beal_gauss_trial_scale tt g) =
        rh_view_map (beal_gauss_trial_tap tt) (\a. g % a)) /\
   (!(tt:beal_gtrial) g.
        beal_gauss_trial_s (beal_gauss_trial_scale tt g) =
        beal_gauss_trial_s tt) /\
   (!(tt:beal_gtrial) g.
        beal_gauss_trial_idx (beal_gauss_trial_scale tt g) =
        beal_gauss_trial_idx tt) /\
   (!(tt:beal_gtrial) g s.
        beal_gauss_trial_site (beal_gauss_trial_scale tt g) s =
        g % beal_gauss_trial_site tt s) /\
   (!(tt:beal_gtrial) g.
        beal_gauss_trial_coeff (beal_gauss_trial_scale tt g) =
        beal_gauss_trial_coeff tt) /\
   (!(tt:beal_gtrial) g.
        beal_gauss_trial_carrier (beal_gauss_trial_scale tt g) =
        beal_gauss_trial_carrier tt)`,
  REWRITE_TAC[beal_gauss_trial_scale; beal_gauss_trial_env;
              beal_gauss_trial_tap; beal_gauss_trial_s; beal_gauss_trial_idx;
              beal_gauss_trial_site; beal_gauss_trial_coeff;
              beal_gauss_trial_carrier]);;

(* Typing of the dilation: a trial on the same nu and X, for every g *)
let BEAL_GAUSS_TRIAL_SCALE = prove
 (`!(k:A ring) nu X (tt:beal_gtrial) g.
        beal_gauss_trial k nu X tt
        ==> beal_gauss_trial k nu X (beal_gauss_trial_scale tt g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_gauss_trial; BEAL_GAUSS_TRIAL_SCALE_CLAUSES;
    RH_VIEW_REL_MAP] THEN ASM_SMT_TAC[]);;

let beal_gauss_trial_dim = new_definition
 `beal_gauss_trial_dim (tt:beal_gtrial) =
    (if FINITE (beal_gauss_trial_carrier tt)
     then lib_rlog (&(CARD (beal_gauss_trial_carrier tt))) else &0) +
    sum (beal_gauss_trial_s tt)
        (\s. lib_rlog (&(CARD (beal_gauss_trial_idx tt s))))`;;

(* An archimedean bound on the geometric mean over assignments and sign      *)
(* copies, uniform on a torus; it can vary with the embedding of the base    *)
(* field                                                                     *)
let beal_gauss_trial_arch = new_definition
 `beal_gauss_trial_arch (k:K ring) (ka:A ring) (nu:idx->bool) (J:Q->bool)
                        (tt:beal_gtrial) (i:K->A)
                        (radius:(K->complex)->idx->real)
                        (M:(K->complex)->real) (sn:Q->idx->bool) <=>
    !sg z. ring_homomorphism (ka,complex_ring) sg /\
           (!v. v IN nu
                ==> norm (z v) =
                    exp (radius (RESTRICTION (ring_carrier k)
                                   (\x. sg (i x))) v))
           ==> ?b:Q->idx->real.
                 (!j x kk.
                     j IN J /\ x IN beal_gauss_trial_carrier tt /\
                     (!s. s IN beal_gauss_trial_s tt
                          ==> kk s IN beal_gauss_trial_idx tt s)
                     ==> product (beal_gauss_trial_s tt)
                           (\s. norm (poly_extend (ka,complex_ring) sg
                                        (\v. if sn j v then --(z v)
                                             else z v)
                                        (beal_gauss_trial_coeff tt s (kk s)
                                                                x))) <=
                         exp (b j x)) /\
                 sum J (\j. sum (beal_gauss_trial_carrier tt) (\x. b j x) /
                            &(CARD (beal_gauss_trial_carrier tt))) /
                 &(CARD J) <=
                 M (RESTRICTION (ring_carrier k) (\x. sg (i x)))`;;

(* ------------------------------------------------------------------------- *)
(* The leg of a trial at a site.                                             *)
(* ------------------------------------------------------------------------- *)

(* The leg of a trial at a site (the binder i of the set is explicit: tt     *)
(* and s are free in the generators and in the condition and must not be     *)
(* bound)                                                                    *)
let beal_gauss_trial_leg = new_definition
 `beal_gauss_trial_leg (ka:A ring) (nu:idx->bool) (tt:beal_gtrial)
                       (a:beal_arena) (p:beal_pmb) (w:idx->real) (s:idx) =
    beal_cone_leg_span p (beal_gauss_trial_carrier tt)
      {(\x. beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w
              (beal_gauss_trial_coeff tt s i x)) |
       i | i IN beal_gauss_trial_idx tt s}`;;

(* Typing of the leg (the span contains 1 by BEAL_GAUSS_TRIAL_UNIT)          *)
let BEAL_GAUSS_TRIAL_LEG = prove
 (`!(ka:A ring) nu X (tt:beal_gtrial) a (p:beal_pmb) w s.
        beal_gauss_trial ka nu X tt /\ FINITE nu /\
        beal_cone_price_model p /\
        beal_gauss_arena ka (beal_cone_pm_ring p) a /\
        s IN beal_gauss_trial_s tt
        ==> beal_cone_leg p X (beal_gauss_trial_leg ka nu tt a p w s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_trial_leg] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPAN THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[BEAL_GAUSS_TRIAL_FIN_IDX];
    REWRITE_TAC[beal_gauss_arena_eval; POLY_EXTEND];
    MP_TAC(ISPECL [`ka:A ring`; `nu:idx->bool`; `X:idx->bool`;
                   `tt:beal_gtrial`; `s:idx`] BEAL_GAUSS_TRIAL_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i0:idx` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[beal_cone_leg_span; IN_ELIM_THM] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_SPANS_BASE THEN
    EXISTS_TAC
     `\x. beal_gauss_arena_eval ka (beal_cone_pm_ring (p:beal_pmb)) nu a w
            (beal_gauss_trial_coeff (tt:beal_gtrial) s i0 x)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[beal_gauss_arena_eval] THEN ASM_SMT_TAC[POLY_EXTEND_1;
        beal_gauss_arena]]]);;

let BEAL_GAUSS_TRIAL_GEN_LEG = prove
 (`!(ka:A ring) nu (tt:beal_gtrial) a (p:beal_pmb) w s.
        beal_cone_leg_gen p (beal_gauss_trial_carrier tt)
          (beal_gauss_trial_leg ka nu tt a p w s)
          (beal_gauss_trial_idx tt s)
          (\i x. beal_gauss_arena_eval ka (beal_cone_pm_ring p) nu a w
                   (beal_gauss_trial_coeff tt s i x))`,
  REWRITE_TAC[beal_cone_leg_gen; beal_gauss_trial_leg]);;

type_invention_error := false;;
