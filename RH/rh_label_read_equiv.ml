(* ========================================================================= *)
(* Changes of labels for reads. Changing the base label of the shares        *)
(* (rh_shares_map_base), swapping two reads (rh_shares_swap), reading the    *)
(* first of two independent factors (rh_shares_prod), subtracting an         *)
(* available share decomposition (rh_shares_subtract), and the corresponding *)
(* identities of read views: pulling back the signal (RH_VIEW_READ_COMAP),   *)
(* swapping two reads (RH_VIEW_READ_SWAP), adding an independent context     *)
(* (RH_VIEW_READ_PROD) and subtracting a decomposition whose parts are held  *)
(* at the sites of the read (RH_VIEW_READ_SUBTRACT).                         *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_label_read.ml, RH/rh_label_shares.ml).     *)
(* - Shares are idx codes ixpair e (ixfun J p). The changes of labels are    *)
(*   maps on codes, with BIJ theorems between the share sets:                *)
(*   RH_SHARES_SWAP for rh_shares_swap, from                                 *)
(*   rh_shares K h (rh_shares J g E x) (\a. y (rh_shares_base a)) (the       *)
(*   shares of a read on rh_shares J g E x) to the same set with the two     *)
(*   reads exchanged; RH_SHARES_PROD for rh_shares_prod, from                *)
(*   rh_shares J g (ixprod E F) (\a. x (ixfst a)) to                         *)
(*   ixprod (rh_shares J g E x) F; RH_SHARES_SUBTRACT for                    *)
(*   rh_shares_subtract J g u, from rh_shares J g E x to                     *)
(*   ixprod E (rh_shares J g {ixunit} (\e. group_id g)).                     *)
(*   rh_shares_swap and rh_shares_prod are the same rearrangement of codes   *)
(*   (a pair whose first entry is a pair: the second entries are exchanged), *)
(*   an involution on the codes (the inverse is the same map). The inverse   *)
(*   of rh_shares_subtract J g u adds the decomposition back (only BIJ is    *)
(*   stated).                                                                *)
(* - That rh_shares_map_base f is surjective is an IMAGE equality, with f    *)
(*   mapping F onto E (IMAGE f F = E): RH_SHARES_MAP_BASE_SURJECTIVE.        *)
(* - Subtraction in the group is group_div g; the hypotheses on u are        *)
(*   stated on J and the carrier of V, with the values of u in the group.    *)
(* - RH_VIEW_READ_COMAP: f maps the carrier F of the new view into the       *)
(*   carrier of V; the new view is rh_view_comap F V f.                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 29 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_label_read.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Changing the base label.                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_shares_map_base = new_definition
 `rh_shares_map_base (f:idx->idx) (z:idx) =
    ixpair (f (rh_shares_base z)) (ixsnd z)`;;

let RH_SHARES_MAP_BASE_BASE = prove
 (`!(f:idx->idx) z.
        rh_shares_base (rh_shares_map_base f z) = f (rh_shares_base z)`,
  REWRITE_TAC[rh_shares_map_base; rh_shares_base; TR_BASIC_IXPAIR]);;

let RH_SHARES_MAP_BASE_PART = prove
 (`!(J:B->bool) (f:idx->idx) z.
        rh_shares_part J (rh_shares_map_base f z) = rh_shares_part J z`,
  REWRITE_TAC[FUN_EQ_THM; rh_shares_map_base; rh_shares_part; TR_BASIC_IXPAIR]);;

let RH_SHARES_MAP_BASE_IN = prove
 (`!(J:B->bool) (g:idx group) E F (x:idx->idx) (f:idx->idx) z.
        (!y. y IN F ==> f y IN E) /\
        z IN rh_shares J g F (\y. x (f y))
        ==> rh_shares_map_base f z IN rh_shares J g E x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_shares; IN_ELIM_THM; rh_shares_map_base; rh_shares_base] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR]);;

let RH_SHARES_MAP_BASE_SURJECTIVE = prove
 (`!(J:B->bool) (g:idx group) E F (x:idx->idx) (f:idx->idx).
        IMAGE f F = E
        ==> IMAGE (rh_shares_map_base f) (rh_shares J g F (\y. x (f y))) =
            rh_shares J g E x`,
  MAP_EVERY X_GEN_TAC [`J:B->bool`; `g:idx group`; `E:idx->bool`;
                       `Fs:idx->bool`; `x:idx->idx`; `f:idx->idx`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `w:idx` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:idx` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RH_SHARES_MAP_BASE_IN THEN
    EXISTS_TAC `Fs:idx->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_IMAGE; rh_shares_map_base; rh_shares_base; TR_BASIC_IXPAIR]]);;

(* ------------------------------------------------------------------------- *)
(* Swapping two reads.                                                       *)
(* ------------------------------------------------------------------------- *)

let rh_shares_swap = new_definition
 `rh_shares_swap (z:idx) =
    ixpair (ixpair (ixfst (ixfst z)) (ixsnd z)) (ixsnd (ixfst z))`;;

let RH_LABEL_READ_EQUIV_SHARES_CODE = prove
 (`!(J:B->bool) (g:idx group) E (x:idx->idx) z.
        z IN rh_shares J g E x
        ==> ?e p. z = ixpair e (ixfun J p) /\ e IN E /\
                  (!i. i IN J ==> p i IN group_carrier g) /\
                  group_sum g J p = x e`,
  REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN MESON_TAC[]);;

let RH_LABEL_READ_EQUIV_SWAP_IN = prove
 (`!(J:B->bool) (K:C->bool) (g:idx group) (h:idx group) E
    (x:idx->idx) (y:idx->idx) z.
        z IN rh_shares K h (rh_shares J g E x) (\a. y (rh_shares_base a))
        ==> rh_shares_swap z IN
            rh_shares J g (rh_shares K h E y) (\b. x (rh_shares_base b)) /\
            rh_shares_swap (rh_shares_swap z) = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP RH_LABEL_READ_EQUIV_SHARES_CODE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:idx` (X_CHOOSE_THEN `q:C->idx`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RH_LABEL_READ_EQUIV_SHARES_CODE) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx` (X_CHOOSE_THEN `p:B->idx`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[rh_shares_swap; TR_BASIC_IXPAIR] THEN
  REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
  ASM_SMT_TAC[rh_shares_base; TR_BASIC_IXPAIR]);;

let RH_SHARES_SWAP = prove
 (`!(J:B->bool) (K:C->bool) (g:idx group) (h:idx group) E
    (x:idx->idx) (y:idx->idx).
        BIJ rh_shares_swap
          (rh_shares K h (rh_shares J g E x) (\a. y (rh_shares_base a)))
          (rh_shares J g (rh_shares K h E y) (\b. x (rh_shares_base b)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN
  MP_TAC(ISPECL [`J:B->bool`; `K:C->bool`; `g:idx group`; `h:idx group`;
                 `E:idx->bool`; `x:idx->idx`; `y:idx->idx`]
    RH_LABEL_READ_EQUIV_SWAP_IN) THEN
  MP_TAC(ISPECL [`K:C->bool`; `J:B->bool`; `h:idx group`; `g:idx group`;
                 `E:idx->bool`; `y:idx->idx`; `x:idx->idx`]
    RH_LABEL_READ_EQUIV_SWAP_IN) THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reading the first of two independent factors.                             *)
(* ------------------------------------------------------------------------- *)

let rh_shares_prod = new_definition
 `rh_shares_prod (z:idx) =
    ixpair (ixpair (ixfst (ixfst z)) (ixsnd z)) (ixsnd (ixfst z))`;;

let RH_LABEL_READ_EQUIV_PROD_IN = prove
 (`!(J:B->bool) (g:idx group) E F (x:idx->idx) z.
        z IN rh_shares J g (ixprod E F) (\a. x (ixfst a))
        ==> rh_shares_prod z IN ixprod (rh_shares J g E x) F /\
            rh_shares_prod (rh_shares_prod z) = z`,
  MAP_EVERY X_GEN_TAC [`J:B->bool`; `g:idx group`; `E:idx->bool`;
                       `Fs:idx->bool`; `x:idx->idx`; `z:idx`] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP RH_LABEL_READ_EQUIV_SHARES_CODE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:idx` (X_CHOOSE_THEN `p:B->idx`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TR_BASIC_IN_IXPROD]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx` (X_CHOOSE_THEN `f:idx`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[rh_shares_prod; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR]);;

let RH_LABEL_READ_EQUIV_PROD_IN_INV = prove
 (`!(J:B->bool) (g:idx group) E F (x:idx->idx) w.
        w IN ixprod (rh_shares J g E x) F
        ==> rh_shares_prod w IN rh_shares J g (ixprod E F) (\a. x (ixfst a)) /\
            rh_shares_prod (rh_shares_prod w) = w`,
  MAP_EVERY X_GEN_TAC [`J:B->bool`; `g:idx group`; `E:idx->bool`;
                       `Fs:idx->bool`; `x:idx->idx`; `w:idx`] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [TR_BASIC_IN_IXPROD] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:idx` (X_CHOOSE_THEN `f:idx`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RH_LABEL_READ_EQUIV_SHARES_CODE) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx` (X_CHOOSE_THEN `p:B->idx`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[rh_shares_prod; TR_BASIC_IXPAIR] THEN
  REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`ixpair e f`; `p:B->idx`] THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD]);;

let RH_SHARES_PROD = prove
 (`!(J:B->bool) (g:idx group) E F (x:idx->idx).
        BIJ rh_shares_prod
          (rh_shares J g (ixprod E F) (\a. x (ixfst a)))
          (ixprod (rh_shares J g E x) F)`,
  ASM_SMT_TAC[BIJ; INJ; SURJ; RH_LABEL_READ_EQUIV_PROD_IN;
    RH_LABEL_READ_EQUIV_PROD_IN_INV]);;

(* ------------------------------------------------------------------------- *)
(* Subtracting a given decomposition.                                        *)
(* ------------------------------------------------------------------------- *)

let rh_shares_subtract = new_definition
 `rh_shares_subtract (J:B->bool) (g:idx group) (u:B->idx->idx) (z:idx) =
    ixpair (rh_shares_base z)
      (ixpair ixunit
         (ixfun J (\i. group_div g (rh_shares_part J z i)
                                   (u i (rh_shares_base z)))))`;;

let RH_LABEL_READ_EQUIV_DIV_MUL = prove
 (`!(G:A group) a b.
        a IN group_carrier G /\ b IN group_carrier G
        ==> group_div G (group_mul G a b) b = a`,
  GROUP_TAC);;

let RH_LABEL_READ_EQUIV_DIV_RCANCEL = prove
 (`!(G:A group) a b c.
        a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
        ==> (group_div G a c = group_div G b c <=> a = b)`,
  SIMP_TAC[group_div; GROUP_MUL_RCANCEL; GROUP_INV]);;

let RH_SHARES_SUBTRACT = prove
 (`!(J:B->bool) (g:idx group) E (x:idx->idx) (u:B->idx->idx).
        abelian_group g /\ FINITE J /\
        (!i e. i IN J /\ e IN E ==> u i e IN group_carrier g) /\
        (!e. e IN E ==> group_sum g J (\i. u i e) = x e)
        ==> BIJ (rh_shares_subtract J g u) (rh_shares J g E x)
                (ixprod E (rh_shares J g {ixunit} (\e. group_id g)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN rh_shares (J:B->bool) (g:idx group) E (x:idx->idx)
        ==> rh_shares_subtract J g (u:B->idx->idx) z IN
            ixprod E (rh_shares J g {ixunit} (\e. group_id g))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MATCH_MP RH_SHARES_IN
      (ASSUME `FINITE (J:B->bool)`)]) THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[rh_shares_subtract; TR_BASIC_IXPAIR_IN_IXPROD; rh_shares;
      IN_ELIM_THM; IN_SING] THEN
    ASM_SMT_TAC[GROUP_DIV; RH_LABEL_READ_GROUP_SUM_DIV; GROUP_DIV_REFL; GROUP_SUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[BIJ; INJ; SURJ] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_shares_subtract; TR_BASIC_IXPAIR;
      TR_BASIC_IXFUN_EQ; RH_LABEL_READ_EQUIV_DIV_RCANCEL; RH_SHARES_IN];
    ALL_TAC] THEN
  X_GEN_TAC `w:idx` THEN REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx` (X_CHOOSE_THEN `v:idx`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o
    MATCH_MP RH_LABEL_READ_EQUIV_SHARES_CODE) THEN
  REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':idx` (X_CHOOSE_THEN `q:B->idx`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `ixpair e (ixfun (J:B->bool)
                (\i. group_mul g ((q:B->idx) i) ((u:B->idx->idx) i e)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[rh_shares; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`e:idx`; `\i. group_mul g ((q:B->idx) i) ((u:B->idx->idx) i e)`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(ISPECL [`g:idx group`; `J:B->bool`; `q:B->idx`;
                   `\i. (u:B->idx->idx) i e`]
       RH_LABEL_READ_GROUP_SUM_MUL) THEN
    ASM_SMT_TAC[GROUP_MUL_LID; GROUP_SUM];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_shares_subtract; rh_shares_base; rh_shares_part; TR_BASIC_IXPAIR;
    TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; RH_LABEL_READ_EQUIV_DIV_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Identities of read views.                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_LABEL_READ_EQUIV_IXPROD_IN = prove
 (`!X Y w. w IN ixprod X Y ==> ixfst w IN X /\ ixsnd w IN Y`,
  REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN MESON_TAC[TR_BASIC_IXPAIR]);;

let RH_VIEW_READ_COMAP = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) F (x:idx->idx)
    (s:B->real^2->bool) (f:idx->idx).
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        (!y. y IN F ==> f y IN rh_view_carrier V)
        ==> rh_view_read J g (rh_view_comap F V f) (\y. x (f y)) s =
            rh_view_comap (rh_shares J g F (\y. x (f y)))
              (rh_view_read J g V x s) (rh_shares_map_base f)`,
  MAP_EVERY X_GEN_TAC [`J:B->bool`; `g:idx group`; `V:(real^2)view`;
    `Fs:idx->bool`; `x:idx->idx`; `s:B->real^2->bool`; `f:idx->idx`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rh_view_carrier (rh_view_comap Fs (V:(real^2)view) f) = Fs`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_COMAP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_READ; RH_VIEW_REL_COMAP;
    RH_SHARES_MAP_BASE_BASE; RH_SHARES_MAP_BASE_PART] THEN
  MAP_EVERY X_GEN_TAC [`t:real^2`; `a:idx`; `b:idx`] THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `rh_view_carrier (V:(real^2)view)`;
    `Fs:idx->bool`; `x:idx->idx`; `f:idx->idx`] RH_SHARES_MAP_BASE_IN) THEN
  ASM_SMT_TAC[RH_LABEL_READ_SHARES_BASE_IN]);;

let RH_LABEL_READ_EQUIV_SWAP_PARTS = prove
 (`!(J:B->bool) (K:C->bool) z.
        rh_shares_base (rh_shares_base (rh_shares_swap z)) =
        rh_shares_base (rh_shares_base z) /\
        rh_shares_part J (rh_shares_swap z) =
        rh_shares_part J (rh_shares_base z) /\
        rh_shares_part K (rh_shares_base (rh_shares_swap z)) =
        rh_shares_part K z`,
  REWRITE_TAC[FUN_EQ_THM; rh_shares_swap; rh_shares_base; rh_shares_part;
              TR_BASIC_IXPAIR]);;

let RH_LABEL_READ_EQUIV_SWAP_MEMS = prove
 (`!(J:B->bool) (K:C->bool) (g:idx group) (h:idx group) E
    (x:idx->idx) (y:idx->idx) z.
        z IN rh_shares K h (rh_shares J g E x) (\a. y (rh_shares_base a))
        ==> rh_shares_base z IN rh_shares J g E x /\
            rh_shares_swap z IN
            rh_shares J g (rh_shares K h E y) (\b. x (rh_shares_base b)) /\
            rh_shares_base (rh_shares_swap z) IN rh_shares K h E y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP RH_LABEL_READ_EQUIV_SWAP_IN) THEN
  ASM_SMT_TAC[RH_LABEL_READ_SHARES_BASE_IN]);;

let RH_VIEW_READ_SWAP = prove
 (`!(J:B->bool) (K:C->bool) (g:idx group) (h:idx group) (V:(real^2)view)
    (x:idx->idx) (y:idx->idx) (s:B->real^2->bool) (t:C->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_view_read K h (rh_view_read J g V x s)
              (\a. y (rh_shares_base a)) t =
            rh_view_comap
              (rh_shares K h (rh_shares J g (rh_view_carrier V) x)
                 (\a. y (rh_shares_base a)))
              (rh_view_read J g (rh_view_read K h V y t)
                 (\b. x (rh_shares_base b)) s)
              rh_shares_swap`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_READ;
    RH_VIEW_REL_COMAP; RH_LABEL_READ_EQUIV_SWAP_PARTS] THEN
  MAP_EVERY X_GEN_TAC [`r:real^2`; `a:idx`; `b:idx`] THEN
  ASM_CASES_TAC
   `(a:idx) IN rh_shares (K:C->bool) (h:idx group)
      (rh_shares (J:B->bool) (g:idx group) (rh_view_carrier (V:(real^2)view))
                 (x:idx->idx))
      (\a. (y:idx->idx) (rh_shares_base a))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `(b:idx) IN rh_shares (K:C->bool) (h:idx group)
      (rh_shares (J:B->bool) (g:idx group) (rh_view_carrier (V:(real^2)view))
                 (x:idx->idx))
      (\a. (y:idx->idx) (rh_shares_base a))` THEN
  ASM_SIMP_TAC[RH_LABEL_READ_EQUIV_SWAP_MEMS] THEN CONV_TAC TAUT);;

let RH_LABEL_READ_EQUIV_PROD_PARTS = prove
 (`!(J:B->bool) z.
        rh_shares_base (ixfst (rh_shares_prod z)) = ixfst (rh_shares_base z) /\
        rh_shares_part J (ixfst (rh_shares_prod z)) = rh_shares_part J z /\
        ixsnd (rh_shares_prod z) = ixsnd (rh_shares_base z)`,
  REWRITE_TAC[FUN_EQ_THM; rh_shares_prod; rh_shares_base; rh_shares_part;
              TR_BASIC_IXPAIR]);;

let RH_LABEL_READ_EQUIV_PROD_MEMS = prove
 (`!(J:B->bool) (g:idx group) E F (x:idx->idx) z.
        z IN rh_shares J g (ixprod E F) (\a. x (ixfst a))
        ==> rh_shares_base z IN ixprod E F /\
            rh_shares_prod z IN ixprod (rh_shares J g E x) F /\
            ixfst (rh_shares_prod z) IN rh_shares J g E x /\
            ixsnd (rh_shares_prod z) IN F`,
  ASM_SMT_TAC[RH_LABEL_READ_EQUIV_PROD_IN; RH_LABEL_READ_SHARES_BASE_IN;
    RH_LABEL_READ_EQUIV_IXPROD_IN]);;

let RH_VIEW_READ_PROD = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (W:(real^2)view)
    (x:idx->idx) (s:B->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_view_read J g (rh_view_prod V W) (\a. x (ixfst a)) s =
            rh_view_comap
              (rh_shares J g (ixprod (rh_view_carrier V) (rh_view_carrier W))
                 (\a. x (ixfst a)))
              (rh_view_prod (rh_view_read J g V x s) W) rh_shares_prod`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_READ;
    RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD; RH_LABEL_READ_EQUIV_PROD_PARTS] THEN
  ASM_SMT_TAC[RH_LABEL_READ_EQUIV_PROD_MEMS]);;

let RH_LABEL_READ_EQUIV_SUBTRACT_PARTS = prove
 (`!(J:B->bool) (g:idx group) (u:B->idx->idx) z.
        ixfst (rh_shares_subtract J g u z) = rh_shares_base z /\
        rh_shares_base (ixsnd (rh_shares_subtract J g u z)) = ixunit /\
        (FINITE J
         ==> !i. i IN J
                 ==> rh_shares_part J (ixsnd (rh_shares_subtract J g u z)) i =
                     group_div g (rh_shares_part J z i)
                       (u i (rh_shares_base z)))`,
  SIMP_TAC[rh_shares_subtract; rh_shares_base; rh_shares_part;
           TR_BASIC_IXPAIR; TR_BASIC_IXAPP_IXFUN]);;

let RH_VIEW_READ_SUBTRACT = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (u:B->idx->idx).
        abelian_group g /\ FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        (!i e. i IN J /\ e IN rh_view_carrier V ==> u i e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> group_sum g J (\i. u i e) = x e) /\
        (!i. i IN J ==> rh_view_has V (vec 0) (u i)) /\
        (!i t. i IN J /\ t IN s i ==> rh_view_has V t (u i))
        ==> rh_view_read J g V x s =
            rh_view_comap (rh_shares J g (rh_view_carrier V) x)
              (rh_view_prod V
                 (rh_view_read J g (rh_view_bot {ixunit}) (\e. group_id g) s))
              (rh_shares_subtract J g u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN rh_shares (J:B->bool) (g:idx group)
          (rh_view_carrier (V:(real^2)view)) (x:idx->idx)
        ==> rh_shares_subtract J g (u:B->idx->idx) z IN
            ixprod (rh_view_carrier V) (rh_shares J g {ixunit} (\e. group_id g))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `rh_view_carrier (V:(real^2)view)`;
                   `x:idx->idx`; `u:B->idx->idx`] RH_SHARES_SUBTRACT) THEN
    ASM_REWRITE_TAC[BIJ; INJ] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_VIEW_EXT; RH_VIEW_REL_READ; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD;
    RH_VIEW_REL_BOT; RH_LABEL_READ_EQUIV_SUBTRACT_PARTS] THEN
  ASM_SMT_TAC[RH_LABEL_READ_EQUIV_IXPROD_IN; RH_SHARES_IN; rh_view_has;
    RH_LABEL_READ_EQUIV_DIV_RCANCEL]);;
