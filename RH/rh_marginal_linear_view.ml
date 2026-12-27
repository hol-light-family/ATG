(* ========================================================================= *)
(* Copies of signals at given sites, views given by a finite list of         *)
(* integer linear signals, and the statement of the marginal bound.          *)
(*                                                                           *)
(*   rh_marginal_observe D J s L     copies of the signals L at the sites s  *)
(*   rh_marginal_linear_view g As U  U is given by integer linear signals    *)
(*   rh_marginal_bound k P g         the statement of the marginal bound     *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_defs.ml and                 *)
(* Tensor/rh_price_view_cost.ml).                                            *)
(* - rh_marginal_observe: the carrier D of the view is explicit, as for      *)
(*   rh_view_join and rh_view_copy; the index set is a set J:B->bool of any  *)
(*   type (FINITE J in the lemmas); the signals L i are functions idx->C of  *)
(*   any type C.                                                             *)
(* - The abelian group is an idx group g:idx group (its elements are idx     *)
(*   codes, as in RH/rh_label_shares.ml, since the group is also used as a   *)
(*   label type). The coordinates are indexed by a set As:B->bool (FINITE    *)
(*   As in rh_marginal_bound); the labels, the functions from As to the      *)
(*   group, are the set of codes ixpi As (\a. group_carrier g) (elements     *)
(*   ixfun As h, values ixapp As v a); the multiple of v a by the integer    *)
(*   c a is group_zpow g (ixapp As v a) (c a) and the sum over As is         *)
(*   group_sum g As (the group is written multiplicatively in HOL).          *)
(*   rh_marginal_linear_view g As U says that U is rh_marginal_observe on    *)
(*   these codes for a finite set of signal indices J:idx->bool; in          *)
(*   particular the carrier of U is the set of codes                         *)
(*   (RH_MARGINAL_LINEAR_VIEW_CARRIER). RH_MARGINAL_LINEAR_VIEW_INTRO takes  *)
(*   index sets of any type.                                                 *)
(* - rh_marginal_bound: the price enters through its value function P (the   *)
(*   predicate rh_price k W (rh_triv_av k) P is a hypothesis of the theorems *)
(*   that need it, RH/rh_marginal_bound.ml); the sites are real^N with       *)
(*   origin vec 0 (as for rh_view_center and rh_price_center). The           *)
(*   quantification is over the views V with a FINITE carrier and the        *)
(*   finite sets As:idx->bool; the typing of TT and of x is explicit: TT has *)
(*   values in the carrier of k and x maps the carrier of V into the codes.  *)
(*   The pull back of U along x is rh_view_comap (rh_view_carrier V) U x.    *)
(*   Costs are real option (NONE the bottom): the inequality is rh_bot_le    *)
(*   and the real difference of central prices enters with SOME. That the    *)
(*   group is finite is not part of rh_marginal_bound; it is a hypothesis    *)
(*   of the theorems.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Tensor/rh_price_view_cost.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Copies of signals.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_marginal_observe = new_definition
 `rh_marginal_observe (D:idx->bool) (J:B->bool) (s:B->S) (L:B->idx->C) =
    rh_view_join D J (\i. rh_view_copy D (s i) (L i))`;;

let RH_MARGINAL_OBSERVE_REL = prove
 (`!D (J:B->bool) (s:B->S) (L:B->idx->C).
     FINITE J
     ==> rh_view_carrier (rh_marginal_observe D J s L) = D /\
         !t x y. rh_view_rel (rh_marginal_observe D J s L) t x y <=>
                 x IN D /\ y IN D /\
                 !i. i IN J /\ t = s i ==> L i x = L i y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[rh_marginal_observe; RH_VIEW_REL_JOIN; RH_VIEW_REL_COPY] THEN
  CONJ_TAC THENL [SET_TAC[]; MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integer linear views.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_marginal_linear_view = new_definition
 `rh_marginal_linear_view (g:idx group) (As:B->bool) (U:(S)view) <=>
    ?J:idx->bool. ?(s:idx->S) (L:idx->idx->idx).
      FINITE J /\
      (!i. i IN J
           ==> ?c:B->int.
                 !v. v IN ixpi As (\a. group_carrier g)
                     ==> L i v =
                         group_sum g As
                           (\a. group_zpow g (ixapp As v a) (c a))) /\
      U = rh_marginal_observe (ixpi As (\a. group_carrier g)) J s L`;;

let RH_MARGINAL_LINEAR_VIEW_INTRO = prove
 (`!(g:idx group) (As:B->bool) (J:K->bool) (s:K->S) (L:K->idx->idx) U.
     FINITE J /\
     (!i. i IN J
          ==> ?c:B->int.
                !v. v IN ixpi As (\a. group_carrier g)
                    ==> L i v =
                        group_sum g As
                          (\a. group_zpow g (ixapp As v a) (c a))) /\
     U = rh_marginal_observe (ixpi As (\a. group_carrier g)) J s L
     ==> rh_marginal_linear_view g As U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_ENUM_LEMMA) THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->K` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[rh_marginal_linear_view] THEN
  MAP_EVERY EXISTS_TAC
   [`ixnums (CARD (J:K->bool))`; `\i:idx. (s:K->S) ((e:idx->K) i)`;
    `\i:idx. (L:K->idx->idx) ((e:idx->K) i)`] THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; RH_VIEW_EXT; RH_MARGINAL_OBSERVE_REL]);;

let RH_MARGINAL_LINEAR_VIEW_CARRIER = prove
 (`!(g:idx group) (As:B->bool) (U:(S)view).
     rh_marginal_linear_view g As U
     ==> rh_view_carrier U = ixpi As (\a. group_carrier g)`,
  ASM_SMT_TAC[rh_marginal_linear_view; RH_MARGINAL_OBSERVE_REL]);;

(* ------------------------------------------------------------------------- *)
(* The statement of the marginal bound.                                      *)
(* ------------------------------------------------------------------------- *)

let rh_marginal_bound = new_definition
 `rh_marginal_bound (k:A ring) (P:(real^N)layout->(idx->A)->real option)
                    (g:idx group) <=>
    !(V:(real^N)view) (TT:idx->A) (As:idx->bool) (x:idx->idx)
     (U:(real^N)view) (U':(real^N)view).
      FINITE (rh_view_carrier V) /\ FINITE As /\
      (!y. y IN rh_view_carrier V ==> TT y IN ring_carrier k) /\
      (!y. y IN rh_view_carrier V ==> x y IN ixpi As (\a. group_carrier g)) /\
      rh_marginal_linear_view g As U /\ rh_marginal_linear_view g As U' /\
      rh_view_has V (vec 0) x /\
      rh_view_le (rh_view_comap (rh_view_carrier V) U x) V
      ==> rh_bot_le
            (rh_price_cost k P
               (rh_view_sup V (rh_view_comap (rh_view_carrier V) U' x)) TT)
            (rh_bot_add (rh_price_cost k P V TT)
               (SOME(rh_price_center k P (rh_view_sup U U') -
                     rh_price_center k P U)))`;;
