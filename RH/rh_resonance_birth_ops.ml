(* ========================================================================= *)
(* Fresh labels and extra legs. Constructors of states and extensions        *)
(* (adding legs, adding fresh labels with legs on old and new labels) and    *)
(* the comparison lemmas for their birth errors.                             *)
(*                                                                           *)
(*   rh_birth_state_more S V            S with the extra legs V              *)
(*   rh_birth_state_fresh S X V         S with fresh labels and the legs V:  *)
(*                                      the labels are ixprod (carrier S) X  *)
(*   RH_BIRTH_STATE_MORE, RH_BIRTH_STATE_FRESH    they are states            *)
(*   RH_BIRTH_STATE_ADD, RH_BIRTH_HOM_MORE, RH_BIRTH_HOM_FRESH               *)
(*                                      the extensions                       *)
(*   RH_BIRTH_SQUARE_MORE, RH_BIRTH_NOMINAL_MORE, RH_BIRTH_BORN_MORE,        *)
(*   RH_BIRTH_NOMINAL_INTERVAL_MORE, RH_BIRTH_HOM_SURJECTIVE_FRESH,          *)
(*   RH_BIRTH_NOMINAL_FRESH                                                  *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_birth_defs.ml.                            *)
(* - The extra legs are a view V with carrier the labels of S (hypothesis    *)
(*   rh_view_carrier V = rh_view_carrier S); S with these legs is            *)
(*   rh_view_sup S V; the legs pulled back along an extension f of S to Tv   *)
(*   are rh_view_comap (carrier Tv) V f.                                     *)
(* - The extension of S to rh_birth_state_more S V and the extension that f  *)
(*   gives between two such states have the projections I and f (no new      *)
(*   constants); RH_BIRTH_STATE_ADD and RH_BIRTH_HOM_MORE say that they are  *)
(*   extensions.                                                             *)
(* - Fresh labels: X is a set X:idx->bool with FINITE X and ~(X = {}); the   *)
(*   labels are ixprod (carrier S) X (Tensor/tr_basic.ml); the first         *)
(*   projection is ixfst, and f acts on the first component as               *)
(*   \x. ixpair (f (ixfst x)) (ixsnd x); the legs are a view V with carrier  *)
(*   ixprod (carrier S) X (hypothesis). The extension of S to                *)
(*   rh_birth_state_fresh S X V has the projection ixfst                     *)
(*   (RH_BIRTH_HOM_FRESH).                                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_birth_square.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Extra legs.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_birth_state_more = new_definition
 `rh_birth_state_more (S:(real^2)view) (V:(real^2)view) = rh_view_sup S V`;;

let RH_BIRTH_STATE_MORE = prove
 (`!(S:(real^2)view) (V:(real^2)view).
        rh_birth_state S /\ rh_view_carrier V = rh_view_carrier S
        ==> rh_birth_state (rh_birth_state_more S V)`,
  ASM_SMT_TAC[rh_birth_state; rh_birth_state_more; RH_VIEW_REL_SUP; INTER_IDEMPOT]);;

let RH_BIRTH_STATE_ADD = prove
 (`!(S:(real^2)view) (V:(real^2)view).
        rh_birth_hom S (rh_birth_state_more S V) I`,
  ASM_SMT_TAC[rh_birth_hom; rh_birth_state_more; rh_view_le; I_THM;
    RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP; RH_VIEW_REL_IN]);;

let RH_BIRTH_HOM_MORE = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (V:(real^2)view) f.
        rh_birth_hom S Tv f /\ rh_view_carrier V = rh_view_carrier S
        ==> rh_birth_hom (rh_birth_state_more S V)
              (rh_birth_state_more Tv
                 (rh_view_comap (rh_view_carrier Tv) V f)) f`,
  ASM_SIMP_TAC[rh_birth_hom; rh_birth_state_more; rh_view_le; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP; IN_INTER; IN_ELIM_THM]);;

let RH_BIRTH_OPS_COMAP_CARRIER = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (V:(real^2)view) f.
        rh_birth_hom S Tv f /\ rh_view_carrier V = rh_view_carrier S
        ==> rh_view_carrier (rh_view_comap (rh_view_carrier Tv) V f) =
            rh_view_carrier Tv`,
  REWRITE_TAC[rh_birth_hom; RH_VIEW_REL_COMAP] THEN ASM_SMT_TAC[]);;

let RH_BIRTH_SQUARE_MORE = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (V:(real^2)view) f.
        rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_hom S Tv f /\
        rh_view_carrier V = rh_view_carrier S
        ==> rh_birth_square S Tv (rh_birth_state_more S V)
              (rh_birth_state_more Tv (rh_view_comap (rh_view_carrier Tv) V f))
              f I I f`,
  ASM_SMT_TAC[rh_birth_square; I_THM; RH_BIRTH_STATE_MORE; RH_BIRTH_STATE_ADD;
    RH_BIRTH_HOM_MORE; rh_birth_state_more; RH_VIEW_REL_SUP; RH_VIEW_REL_CENTER;
    RH_VIEW_REL_COMAP; RH_BIRTH_OPS_COMAP_CARRIER]);;

let RH_BIRTH_NOMINAL_MORE = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (V:(real^2)view) f b e
    (kty:K->bool) (lty:L->bool).
        rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_hom S Tv f /\
        rh_view_carrier V = rh_view_carrier S /\
        rh_birth_nominal S Tv f b e kty lty
        ==> rh_birth_nominal (rh_birth_state_more S V)
              (rh_birth_state_more Tv (rh_view_comap (rh_view_carrier Tv) V f))
              f b e kty lty`,
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[RH_BIRTH_NOMINAL_PUSH; RH_BIRTH_SQUARE_MORE]);;

let RH_BIRTH_BORN_MORE = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (V:(real^2)view) f e
    (kty:K->bool) (lty:L->bool).
        rh_view_carrier V = rh_view_carrier S /\
        rh_birth_born S Tv f e kty lty
        ==> rh_birth_born (rh_birth_state_more S V)
              (rh_birth_state_more Tv (rh_view_comap (rh_view_carrier Tv) V f))
              f e kty lty`,
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[RH_BIRTH_BORN_PUSH; RH_BIRTH_SQUARE_MORE;
                          rh_birth_born]);;

let RH_BIRTH_NOMINAL_INTERVAL_MORE = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (V:(real^2)view) f b e
    (kty:K->bool) (lty:L->bool).
        rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_hom S Tv f /\
        rh_view_carrier V = rh_view_carrier S /\
        rh_birth_nominal S Tv f b e kty lty
        ==> rh_birth_increment (rh_view_sup S V)
              (rh_view_sup Tv (rh_view_comap (rh_view_carrier Tv) V f)) b e kty /\
            rh_birth_increment (rh_view_sup S V)
              (rh_view_sup Tv (rh_view_comap (rh_view_carrier Tv) V f)) b e lty`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[GSYM rh_birth_state_more] THEN
  MATCH_MP_TAC RH_BIRTH_NOMINAL_INTERVAL THEN EXISTS_TAC `f:idx->idx` THEN
  ASM_SIMP_TAC[RH_BIRTH_STATE_MORE; RH_BIRTH_HOM_MORE; RH_BIRTH_NOMINAL_MORE;
               RH_BIRTH_OPS_COMAP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Fresh labels.                                                             *)
(* ------------------------------------------------------------------------- *)

let rh_birth_state_fresh = new_definition
 `rh_birth_state_fresh (S:(real^2)view) (X:idx->bool) (V:(real^2)view) =
    rh_view_sup (rh_view_comap (ixprod (rh_view_carrier S) X) S ixfst) V`;;

let RH_BIRTH_OPS_FRESH_REL = prove
 (`!(S:(real^2)view) X (V:(real^2)view) s x y.
        rh_view_rel (rh_birth_state_fresh S X V) s x y <=>
        x IN ixprod (rh_view_carrier S) X /\ y IN ixprod (rh_view_carrier S) X /\
        rh_view_rel S s (ixfst x) (ixfst y) /\ rh_view_rel V s x y`,
  REWRITE_TAC[rh_birth_state_fresh; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP] THEN
  MESON_TAC[]);;

let RH_BIRTH_OPS_FRESH_CARRIER = prove
 (`!(S:(real^2)view) X (V:(real^2)view).
        rh_view_carrier V = ixprod (rh_view_carrier S) X
        ==> rh_view_carrier (rh_birth_state_fresh S X V) =
            ixprod (rh_view_carrier S) X`,
  ASM_REWRITE_TAC[rh_birth_state_fresh; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP] THEN
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]);;

let RH_BIRTH_OPS_FRESH_W_CARRIER = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) X (V:(real^2)view) f.
        rh_birth_hom S Tv f /\
        rh_view_carrier V = ixprod (rh_view_carrier S) X
        ==> rh_view_carrier
              (rh_view_comap (ixprod (rh_view_carrier Tv) X) V
                 (\x. ixpair (f (ixfst x)) (ixsnd x))) =
            ixprod (rh_view_carrier Tv) X`,
  ASM_REWRITE_TAC[rh_birth_hom; RH_VIEW_REL_COMAP] THEN
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR]);;

let RH_BIRTH_STATE_FRESH = prove
 (`!(S:(real^2)view) X (V:(real^2)view).
        rh_birth_state S /\ FINITE X /\ ~(X = {}) /\
        rh_view_carrier V = ixprod (rh_view_carrier S) X
        ==> rh_birth_state (rh_birth_state_fresh S X V)`,
  ASM_SMT_TAC[rh_birth_state; RH_BIRTH_OPS_FRESH_CARRIER; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_IN_IXPROD]);;

let RH_BIRTH_HOM_FRESH = prove
 (`!(S:(real^2)view) X (V:(real^2)view).
        rh_birth_hom S (rh_birth_state_fresh S X V) ixfst`,
  ASM_SIMP_TAC[rh_birth_hom; rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER;
    rh_birth_state_fresh; RH_VIEW_REL_SUP; IN_INTER;
    IN_ELIM_THM; RH_VIEW_REL_IN]);;

let RH_BIRTH_HOM_SURJECTIVE_FRESH = prove
 (`!(S:(real^2)view) X (V:(real^2)view).
        ~(X = {}) /\ rh_view_carrier V = ixprod (rh_view_carrier S) X
        ==> !y. y IN rh_view_carrier S
                ==> ?x. x IN rh_view_carrier (rh_birth_state_fresh S X V) /\
                        ixfst x = y`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_BIRTH_OPS_FRESH_CARRIER] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IN_IXPROD]);;

let RH_BIRTH_OPS_FRESH_HOM_R = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) X (V:(real^2)view) f.
        rh_birth_hom S Tv f /\
        rh_view_carrier V = ixprod (rh_view_carrier S) X
        ==> rh_birth_hom (rh_birth_state_fresh S X V)
              (rh_birth_state_fresh Tv X
                 (rh_view_comap (ixprod (rh_view_carrier Tv) X) V
                    (\x. ixpair (f (ixfst x)) (ixsnd x))))
              (\x. ixpair (f (ixfst x)) (ixsnd x))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_birth_hom; RH_BIRTH_OPS_FRESH_CARRIER;
    RH_BIRTH_OPS_FRESH_W_CARRIER] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[rh_birth_hom; rh_view_le; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_CENTER] (ASSUME `rh_birth_hom (S:(real^2)view) Tv f`)) THEN
  ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR; rh_view_le; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_CENTER; RH_BIRTH_OPS_FRESH_REL]);;

let RH_BIRTH_NOMINAL_FRESH = prove
 (`!(S:(real^2)view) X (V:(real^2)view) b e (kty:K->bool) (lty:L->bool).
        rh_birth_state S /\ FINITE X /\ ~(X = {}) /\
        rh_view_carrier V = ixprod (rh_view_carrier S) X /\
        (!Tv f. rh_birth_state Tv /\ rh_birth_hom S Tv f
                ==> rh_birth_increment Tv
                      (rh_view_sup
                         (rh_view_comap (ixprod (rh_view_carrier Tv) X) Tv ixfst)
                         (rh_view_comap (ixprod (rh_view_carrier Tv) X) V
                            (\x. ixpair (f (ixfst x)) (ixsnd x)))) b e kty /\
                    rh_birth_increment Tv
                      (rh_view_sup
                         (rh_view_comap (ixprod (rh_view_carrier Tv) X) Tv ixfst)
                         (rh_view_comap (ixprod (rh_view_carrier Tv) X) V
                            (\x. ixpair (f (ixfst x)) (ixsnd x)))) b e lty)
        ==> rh_birth_nominal S (rh_birth_state_fresh S X V) ixfst b e kty lty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_BIRTH_NOMINAL_OF_EXISTS THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`rh_birth_state_fresh Tv X
     (rh_view_comap (ixprod (rh_view_carrier (Tv:(real^2)view)) X)
        (V:(real^2)view) (\x. ixpair ((f:idx->idx) (ixfst x)) (ixsnd x)))`;
  `\x. ixpair ((f:idx->idx) (ixfst x)) (ixsnd x)`; `ixfst`] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[rh_birth_state_fresh]] THEN
  ASM_SIMP_TAC[rh_birth_square; RH_BIRTH_STATE_FRESH; RH_BIRTH_HOM_FRESH;
    RH_BIRTH_OPS_FRESH_HOM_R; TR_BASIC_IXPAIR; RH_BIRTH_OPS_FRESH_CARRIER;
    RH_BIRTH_OPS_FRESH_W_CARRIER] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN ASM_SMT_TAC[TR_BASIC_IXPAIR];
  ASM_SMT_TAC[RH_VIEW_REL_CENTER; RH_BIRTH_OPS_FRESH_REL; RH_VIEW_REL_COMAP;
    TR_BASIC_IXPAIR; TR_BASIC_IN_IXPROD]]);;
