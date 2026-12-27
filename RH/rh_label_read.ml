(* ========================================================================= *)
(* Finite additive reads. A read of a signal x on a finite family of site    *)
(* sets s extends a view on the labels E to a view on the shares             *)
(* (rh_shares, RH/rh_label_shares.ml): the old view on the base label, a     *)
(* copy of all the shares at the origin and a copy of share i at the sites   *)
(* of s i. An available decomposition of x into parts held on the s i        *)
(* (rh_view_shared), its calculus (RH_VIEW_SHARED_PULL, _SINGLE),            *)
(* the baseline of a read (the central price of the read of the zero signal  *)
(* on the one-point view) and the mask cost (the central price increment of  *)
(* a read minus its baseline).                                               *)
(*                                                                           *)
(*   rh_view_read J g V x s            the read of x on the site sets s      *)
(*   rh_view_shared J g V x s          x has an available decomposition      *)
(*   rh_price_baseline k P J g s       the baseline of a read                *)
(*   rh_price_mask_cost k P J g V x s  the mask cost of a read               *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_label_shares.ml, RH/rh_label_holds.ml      *)
(* and Tensor/rh_price_view_cost.ml).                                        *)
(* - Views are V:(real^2)view (the labels E are the carrier of V). The       *)
(*   index set is J:B->bool of any type B, FINITE in the theorems; the       *)
(*   family of site sets is s:B->real^2->bool with FINITE (s i) for i IN J   *)
(*   (values off J are irrelevant). The group of the signal is an abelian    *)
(*   group g:idx group (group_mul is its sum, group_id its zero), and the    *)
(*   signal is x:idx->idx, with values in group_carrier g on the carrier     *)
(*   where the theorems need it. Sums over the index set are group_sum g J.  *)
(* - The read is a view on rh_shares J g (rh_view_carrier V) x, defined as   *)
(*   the supremum of the pullback of V along rh_shares_base, the copy of     *)
(*   rh_shares_part J at the origin vec 0 and the join over J of the copies  *)
(*   of the share i at the sites of s i. RH_VIEW_REL_READ gives its carrier  *)
(*   and relation; at the origin the relation asks equality of the parts on  *)
(*   J.                                                                      *)
(* - rh_view_shared: the parts are p:B->idx->idx with values in the group    *)
(*   on J and the carrier; the sum condition is stated on the carrier of V.  *)
(* - Prices enter through their value functions                              *)
(*   P:(real^2)layout->(idx->A)->real option with the field k:A ring, as     *)
(*   for rh_price_center. The one-point view is rh_view_bot {ixunit}, the    *)
(*   zero signal is \e. group_id g. Baseline and mask cost are defined for   *)
(*   any P; that P is a price enters the theorems as a hypothesis            *)
(*   (rh_flex_price, rh_plane_price, rh_cold_price).                         *)
(* - The pullback of a view V along f is rh_view_comap Y V f, Y the carrier  *)
(*   of the target view (in RH_VIEW_SHARED_PULL, the carrier of W).          *)
(* - RH_VIEW_READ_FINITE and RH_VIEW_READ_NONEMPTY: the carrier of the read  *)
(*   is finite and not empty.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_label_shares.ml";;
needs "Tensor/rh_price_view_cost.ml";;
needs "Tensor/rh_price_view_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The read view.                                                            *)
(* ------------------------------------------------------------------------- *)

let rh_view_read = new_definition
 `rh_view_read (J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
               (s:B->real^2->bool) =
    rh_view_sup
      (rh_view_comap (rh_shares J g (rh_view_carrier V) x) V rh_shares_base)
      (rh_view_sup
         (rh_view_copy (rh_shares J g (rh_view_carrier V) x) (vec 0)
                       (rh_shares_part J))
         (rh_view_join (rh_shares J g (rh_view_carrier V) x) J
            (\i. rh_view_copies (rh_shares J g (rh_view_carrier V) x) (s i)
                                (\z. rh_shares_part J z i))))`;;

(* ------------------------------------------------------------------------- *)
(* Available decompositions on the center.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_view_shared = new_definition
 `rh_view_shared (J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
                 (s:B->real^2->bool) <=>
    ?p:B->idx->idx.
        (!i e. i IN J /\ e IN rh_view_carrier V ==> p i e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> group_sum g J (\i. p i e) = x e) /\
        (!i. i IN J ==> rh_view_holds_on (rh_view_center V) (s i) (p i))`;;

(* ------------------------------------------------------------------------- *)
(* The relation of a read.                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_LABEL_READ_SHARES_BASE_IN = prove
 (`!(J:B->bool) (g:idx group) E (x:idx->idx) z.
        z IN rh_shares J g E x ==> rh_shares_base z IN E`,
  REWRITE_TAC[rh_shares; IN_ELIM_THM; rh_shares_base] THEN
  MESON_TAC[TR_BASIC_IXPAIR]);;

let RH_LABEL_READ_PART_EQ = prove
 (`!(J:B->bool) (g:idx group) E (x:idx->idx) a b.
        FINITE J /\ a IN rh_shares J g E x /\ b IN rh_shares J g E x
        ==> (rh_shares_part J a = rh_shares_part J b <=>
             !i. i IN J ==> rh_shares_part J a i = rh_shares_part J b i)`,
  ASM_SMT_TAC[RH_SHARES_IN; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_EQ;
    RH_SHARES_PART_ETA]);;

let RH_LABEL_READ_GROUP_SUM_MUL = prove
 (`!(G:A group) (k:K->bool) f g.
        abelian_group G /\ FINITE k /\
        (!i. i IN k ==> f i IN group_carrier G /\ g i IN group_carrier G)
        ==> group_sum G k (\i. group_mul G (f i) (g i)) =
            group_mul G (group_sum G k f) (group_sum G k g)`,
  ASM_SIMP_TAC[GROUP_SUM_MUL; FINITE_RESTRICT; pairwise; abelian_group]);;

let RH_LABEL_READ_GROUP_SUM_INV = prove
 (`!(G:A group) (k:K->bool) f.
        abelian_group G /\ FINITE k /\ (!i. i IN k ==> f i IN group_carrier G)
        ==> group_sum G k (\i. group_inv G (f i)) =
            group_inv G (group_sum G k f)`,
  ASM_SIMP_TAC[GROUP_SUM_INV; FINITE_RESTRICT; pairwise; abelian_group]);;

let RH_LABEL_READ_GROUP_SUM_DIV = prove
 (`!(G:A group) (k:K->bool) f g.
        abelian_group G /\ FINITE k /\
        (!i. i IN k ==> f i IN group_carrier G /\ g i IN group_carrier G)
        ==> group_sum G k (\i. group_div G (f i) (g i)) =
            group_div G (group_sum G k f) (group_sum G k g)`,
  ASM_SIMP_TAC[group_div; RH_LABEL_READ_GROUP_SUM_MUL; GROUP_INV;
    RH_LABEL_READ_GROUP_SUM_INV]);;

let RH_LABEL_READ_GROUP_SUM_DELTA = prove
 (`!(G:A group) (s:K->bool) i a.
        i IN s /\ a IN group_carrier G
        ==> group_sum G s (\j. if j = i then a else group_id G) = a`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G {i:K} (\j. if j = i then (a:A) else group_id G)` THEN
  ASM_SMT_TAC[GROUP_SUM_SUPERSET; SING_SUBSET; GROUP_SUM_SING]);;

let RH_VIEW_REL_READ = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_view_carrier (rh_view_read J g V x s) =
              rh_shares J g (rh_view_carrier V) x /\
            !t a b. rh_view_rel (rh_view_read J g V x s) t a b <=>
                    a IN rh_shares J g (rh_view_carrier V) x /\
                    b IN rh_shares J g (rh_view_carrier V) x /\
                    rh_view_rel V t (rh_shares_base a) (rh_shares_base b) /\
                    (t = vec 0
                     ==> !i. i IN J
                             ==> rh_shares_part J a i = rh_shares_part J b i) /\
                    (!i. i IN J /\ t IN s i
                         ==> rh_shares_part J a i = rh_shares_part J b i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D = rh_shares (J:B->bool) (g:idx group)
                    (rh_view_carrier (V:(real^2)view)) (x:idx->idx)` THEN
  ASM_SIMP_TAC[rh_view_read; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP; RH_VIEW_REL_COPY;
    RH_VIEW_REL_JOIN; RH_VIEW_REL_COPIES] THEN
  ASM_SMT_TAC[RH_LABEL_READ_PART_EQ; RH_LABEL_READ_SHARES_BASE_IN]);;

let RH_VIEW_READ_FINITE = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE (rh_view_carrier V) /\ FINITE (group_carrier g)
        ==> FINITE (rh_view_carrier (rh_view_read J g V x s))`,
  ASM_SIMP_TAC[RH_VIEW_REL_READ; RH_SHARES_FINITE]);;

let RH_VIEW_READ_NONEMPTY = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        abelian_group g /\ FINITE J /\ ~(J = {}) /\
        (!i. i IN J ==> FINITE (s i)) /\ ~(rh_view_carrier V = {}) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g)
        ==> ~(rh_view_carrier (rh_view_read J g V x s) = {})`,
  ASM_SMT_TAC[RH_VIEW_REL_READ; RH_SHARES_NONEMPTY]);;

let RH_VIEW_COMAP_LE_READ = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        rh_view_le
          (rh_view_comap (rh_shares J g (rh_view_carrier V) x) V rh_shares_base)
          (rh_view_read J g V x s)`,
  REWRITE_TAC[rh_view_read; RH_VIEW_LE_SUP]);;

let RH_VIEW_HAS_READ_PART = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) i t.
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\ i IN J /\ t IN s i
        ==> rh_view_has (rh_view_read J g V x s) t
                        (\z. rh_shares_part J z i)`,
  ASM_SIMP_TAC[rh_view_has; RH_VIEW_REL_READ]);;

let RH_VIEW_SHARED_READ = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_view_shared J g (rh_view_read J g V x s)
                           (\z. x (rh_shares_base z)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_shared] THEN
  EXISTS_TAC `\i z. rh_shares_part (J:B->bool) z i` THEN
  ASM_SIMP_TAC[RH_VIEW_REL_READ] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_SHARES_IN];
    REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[RH_SHARES_SUM_PART];
    ASM_SMT_TAC[rh_view_holds_on; RH_VIEW_HAS_HOLDS; RH_VIEW_HAS_CENTER;
      RH_VIEW_HAS_READ_PART]]);;

let RH_VIEW_CENTER_READ = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_view_center (rh_view_read J g V x s) =
            rh_view_read J g (rh_view_center V) x s`,
  ASM_SMT_TAC[RH_VIEW_EXT; RH_VIEW_REL_CENTER; RH_VIEW_REL_READ; RH_SHARES_EXT]);;

(* ------------------------------------------------------------------------- *)
(* Calculus of available decompositions.                                     *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_SHARED_PULL = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (W:(real^2)view)
    (x:idx->idx) (s:B->real^2->bool) (f:idx->idx).
        rh_view_shared J g V x s /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V f) (rh_view_center W)
        ==> rh_view_shared J g W (\e. x (f e)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_shared] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `p:B->idx->idx` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (W:(real^2)view)
                    ==> (f:idx->idx) e IN rh_view_carrier (V:(real^2)view)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RH_VIEW_LE_CARRIER_LEMMA) THEN
    ASM_SIMP_TAC[RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `\i e. (p:B->idx->idx) i ((f:idx->idx) e)` THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:(real^2)view`; `W:(real^2)view`; `f:idx->idx`;
                 `(s:B->real^2->bool) i`; `(p:B->idx->idx) i`]
    RH_VIEW_HOLDS_ON_PULL_CENTER) THEN
  ASM_SIMP_TAC[]);;

let RH_VIEW_SHARED_SINGLE = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) i.
        abelian_group g /\ FINITE J /\ i IN J /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        rh_view_holds_on (rh_view_center V) (s i) x
        ==> rh_view_shared J g V x s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_view_shared] THEN
  EXISTS_TAC `\(j:B) (e:idx). if j = (i:B) then (x:idx->idx) e
                             else group_id (g:idx group)` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID];
    ASM_SMT_TAC[RH_LABEL_READ_GROUP_SUM_DELTA];
    X_GEN_TAC `j:B` THEN DISCH_TAC THEN ASM_CASES_TAC `j:B = i` THEN
    ASM_REWRITE_TAC[ETA_AX; rh_view_holds_on; RH_VIEW_HOLDS_CONST] THEN
    ASM_SMT_TAC[rh_view_holds_on]]);;

(* ------------------------------------------------------------------------- *)
(* Baseline and mask cost.                                                   *)
(* ------------------------------------------------------------------------- *)

let rh_price_baseline = new_definition
 `rh_price_baseline (k:A ring) (P:plane_price)
                    (J:B->bool) (g:idx group) (s:B->real^2->bool) =
    rh_price_center k P
      (rh_view_read J g (rh_view_bot {ixunit}) (\e. group_id g) s)`;;

let rh_price_mask_cost = new_definition
 `rh_price_mask_cost (k:A ring) (P:plane_price)
                     (J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
                     (s:B->real^2->bool) =
    (rh_price_center k P (rh_view_read J g V x s) - rh_price_center k P V) -
    rh_price_baseline k P J g s`;;
