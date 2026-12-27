(* ========================================================================= *)
(* The knowledge theorem. Available decompositions (rh_view_shared) are      *)
(* closed under group maps, sums and biadditive maps (on the intersected     *)
(* mask rh_inter_mask, whose profile dominates the infimal convolution); an  *)
(* available decomposition makes a signal valid on the mask profile; the     *)
(* rules for maps, sums and biadditive maps transfer to validity after       *)
(* reading both inputs; the fresh read costs and the third read of a fresh   *)
(* value; the maximum rule in Z/q^n by the marginal bound. These theorems    *)
(* are the read-knowledge rules; no predicate names them. Behind them        *)
(* stand the rule of reads once more (RH_COLD_PRICE_VALID_OF_READ) and the   *)
(* theorems that cite the rules (negatives, and                              *)
(* RH_COLD_PRICE_READ_COST_EQ_OF_SUB_VALID).                                 *)
(*                                                                           *)
(*   rh_inter_mask s t ij                the intersected mask                *)
(*   RH_INTER_MASK_ATTAINED, RH_VIEW_SHARED_MAP, RH_VIEW_SHARED_ADD,         *)
(*   RH_VIEW_SHARED_BIADD, RH_COLD_PRICE_VALID_OF_SHARED,                    *)
(*   RH_COLD_PRICE_READ_COST_FRESH, RH_COLD_PRICE_FRESH_THIRD,               *)
(*   RH_READ_FREE_COST_VALID_TRANSFER    (internal)                          *)
(*   RH_READ_FREE_COST_HOLDS, _CONST, _MAP, _ADD, _BIADD, _SUP               *)
(*                     (the read-knowledge rules)                            *)
(*   RH_COLD_PRICE_VALID_OF_READ         (the rule of reads once more)       *)
(*   RH_COLD_PRICE_VALID_NEG             (negatives)                         *)
(*   RH_COLD_PRICE_READ_COST_EQ_OF_SUB_VALID                                 *)
(*                     (translating a signal by a known value)               *)
(*                                                                           *)
(* Encoding (conventions of RH/rh_read_finite_read.ml,                       *)
(* RH/rh_read_cost_bounds.ml and RH/rh_price_geometry_lattice.ml).           *)
(* - The read-knowledge rules are the seven theorems                         *)
(*   RH_READ_FREE_COST_HOLDS .. _SUP, one for each rule, for every type A    *)
(*   of the field (polymorphic theorems), together with the finite read      *)
(*   law (RH_FINITE_READ of RH/rh_read_cost_bounds.ml).                      *)
(* - RH_COLD_PRICE_VALID_OF_READ states the rule of reads once more, for     *)
(*   index sets of any type; it and the theorems behind it go with           *)
(*   RH/rh_read_finite_read.ml and                                           *)
(*   RH/rh_read_cost_comparison.ml (encoding notes there) and stand here     *)
(*   because their proofs cite the rules or the lemmas behind them.          *)
(* - The intersected mask is rh_inter_mask s t on J CROSS K: the vertices    *)
(*   of the intersection of the hulls (the infimum of two cells is INTER,    *)
(*   RH/rh_price_geometry_lattice.ml).                                       *)
(* - Maps and biadditive maps of groups as in RH/rh_read_finite_read.ml;     *)
(*   the sum of two signals is \e. group_mul g (x e) (y e); points of the    *)
(*   plane are z, z1, z2.                                                    *)
(* - RH_READ_FREE_COST_VALID_TRANSFER is the lemma behind the rules _MAP,    *)
(*   _ADD and _BIADD.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_read_cost_bounds.ml";;
needs "RH/rh_read_cost_comparison.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_read_baseline.ml";;
needs "RH/rh_marginal_third_read.ml";;
needs "RH/rh_label_mask_convexity.ml";;
needs "RH/rh_label_cell.ml";;
needs "RH/rh_price_geometry_lattice.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Operations on available decompositions.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_inter_mask = new_definition
 `rh_inter_mask (s:B->real^2->bool) (t:C->real^2->bool) (ij:B#C) =
    rh_cell_vertices
      (rh_cell_hull (s (FST ij)) INTER rh_cell_hull (t (SND ij)))`;;

let RH_INTER_MASK_ATTAINED = prove
 (`!(J:B->bool) (K:C->bool) (s:B->real^2->bool) (t:C->real^2->bool)
    (z:real^2).
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j))
        ==> ?z1 z2. z = z1 + z2 /\
                    rh_profile_fun (rh_profile_mask J s) z1 +
                    rh_profile_fun (rh_profile_mask K t) z2 <=
                    rh_profile_fun
                      (rh_profile_mask (J CROSS K) (rh_inter_mask s t)) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(J:B->bool) CROSS (K:C->bool)`;
                 `rh_inter_mask (s:B->real^2->bool) (t:C->real^2->bool)`;
                 `z:real^2`] RH_PROFILE_EXISTS_MASK_EQ) THEN
  ASM_SIMP_TAC[FINITE_CROSS; CROSS_EQ_EMPTY; EXISTS_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:B` (X_CHOOSE_THEN `j:C` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[rh_inter_mask] THEN
  SUBGOAL_THEN
   `rh_cell (rh_cell_hull ((s:B->real^2->bool) i) INTER
             rh_cell_hull ((t:C->real^2->bool) j))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_CELL_INF THEN ASM_SIMP_TAC[RH_CELL_HULL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PROFILE_SPAN_VERTICES; RH_CELL_PROFILE_APPLY; RH_CELL_SUPPORT_INF;
    RH_CELL_HULL] THEN
  MP_TAC(ISPECL [`rh_cell_support (rh_cell_hull ((s:B->real^2->bool) i))`;
                 `rh_cell_support (rh_cell_hull ((t:C->real^2->bool) j))`;
                 `z:real^2`] RH_PL_FINITE_CONV_ATTAIN) THEN
  ASM_SIMP_TAC[RH_CELL_FINITE_CONV_SUPPORT; RH_CELL_HULL] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:real^2` (X_CHOOSE_THEN `z2:real^2`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`z1:real^2`; `z2:real^2`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`J:B->bool`; `s:B->real^2->bool`; `i:B`]
      RH_PROFILE_MASK_LE);
    MP_TAC(ISPECL [`K:C->bool`; `t:C->real^2->bool`; `j:C`]
      RH_PROFILE_MASK_LE)] THEN
  ASM_SIMP_TAC[rh_profile_le; rh_profile_span; RH_CELL_PROFILE_APPLY;
               RH_CELL_HULL]);;

let RH_READ_FREE_COST_HOM_SUM = prove
 (`!(G:A group) (H:B group) (m:A->B) (k:K->bool) f.
        abelian_group G /\ abelian_group H /\ group_homomorphism (G,H) m /\
        FINITE k /\ (!i. i IN k ==> f i IN group_carrier G)
        ==> m (group_sum G k f) = group_sum H k (\i. m (f i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `m:A->B`; `k:K->bool`; `f:K->A`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; o_DEF]);;

let RH_VIEW_SHARED_MAP = prove
 (`!(J:B->bool) (g:idx group) (h:idx group) (V:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool) (m:idx->idx).
        abelian_group g /\ abelian_group h /\ FINITE J /\
        group_homomorphism (g,h) m /\ rh_view_shared J g V x s
        ==> rh_view_shared J h V (\e. m (x e)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_shared] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `u:B->idx->idx` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `\i e. (m:idx->idx) ((u:B->idx->idx) i e)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP th (ASSUME `e IN rh_view_carrier (V:(real^2)view)`))]) THEN
    ASM_SMT_TAC[RH_READ_FREE_COST_HOM_SUM];
    ASM_SMT_TAC[RH_VIEW_HOLDS_ON_MAP]]);;

let RH_VIEW_SHARED_ADD = prove
 (`!(J:B->bool) (g:idx group) (V:(real^2)view) (x:idx->idx) (y:idx->idx)
    (s:B->real^2->bool).
        abelian_group g /\ FINITE J /\
        rh_view_shared J g V x s /\ rh_view_shared J g V y s
        ==> rh_view_shared J g V (\e. group_mul g (x e) (y e)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_shared] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B->idx->idx` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `v:B->idx->idx` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `\i e. group_mul (g:idx group) ((u:B->idx->idx) i e)
                      ((v:B->idx->idx) i e)` THEN
  ASM_SIMP_TAC[GROUP_MUL; RH_LABEL_READ_GROUP_SUM_MUL; RH_VIEW_HOLDS_ON_MAP2; ETA_AX]);;

let RH_VIEW_SHARED_BIADD = prove
 (`!(J:B->bool) (K:C->bool) (g:idx group) (h:idx group) (l:idx group)
    (V:(real^2)view) (x:idx->idx) (y:idx->idx) (s:B->real^2->bool)
    (t:C->real^2->bool) (m:idx->idx->idx).
        abelian_group g /\ abelian_group h /\ abelian_group l /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ (!j. j IN K ==> FINITE (t j)) /\
        (!a. a IN group_carrier g ==> group_homomorphism (h,l) (m a)) /\
        (!b. b IN group_carrier h ==> group_homomorphism (g,l) (\a. m a b)) /\
        rh_view_shared J g V x s /\ rh_view_shared K h V y t
        ==> rh_view_shared (J CROSS K) l V (\e. m (x e) (y e))
              (rh_inter_mask s t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_shared] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B->idx->idx` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `v:C->idx->idx` STRIP_ASSUME_TAC))))))))))) THEN
  EXISTS_TAC `\ij e. (m:idx->idx->idx) ((u:B->idx->idx) (FST ij) e)
                       ((v:C->idx->idx) (SND ij) e)` THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:idx->idx) e IN group_carrier (g:idx group) /\
                  (y:idx->idx) e IN group_carrier (h:idx group)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum (l:idx group) ((J:B->bool) CROSS (K:C->bool))
        (\ij. (m:idx->idx->idx) ((u:B->idx->idx) (FST ij) e)
                ((v:C->idx->idx) (SND ij) e)) =
      group_sum l J (\i. group_sum l K (\j. m (u i e) (v j e)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:idx group`; `J:B->bool`; `\i:B. (K:C->bool)`;
                     `\i j. (m:idx->idx->idx) ((u:B->idx->idx) i e)
                              ((v:C->idx->idx) j e)`]
        ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[GSYM CROSS] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[FUN_EQ_THM; FORALL_PAIR_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (l:idx group) (J:B->bool)
        (\i. (m:idx->idx->idx) ((u:B->idx->idx) i e) ((y:idx->idx) e))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [GSYM(MATCH_MP th (ASSUME `e IN rh_view_carrier (V:(real^2)view)`))]) THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`h:idx group`; `l:idx group`;
                     `(m:idx->idx->idx) ((u:B->idx->idx) i e)`; `K:C->bool`;
                     `\j. (v:C->idx->idx) j e`] RH_READ_FREE_COST_HOM_SUM) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
        [GSYM(MATCH_MP th (ASSUME `e IN rh_view_carrier (V:(real^2)view)`))]) THEN
      ASM_SMT_TAC[RH_READ_FREE_COST_HOM_SUM]];
    ASM_SMT_TAC[rh_view_holds_on; rh_inter_mask; RH_CELL_VERTICES_SUBSET; RH_CELL_INF; RH_CELL_HULL;
      RH_VIEW_HOLDS_MAP2; RH_VIEW_HOLDS_ON_HULL_IFF]]);;

(* ------------------------------------------------------------------------- *)
(* Validity from available decompositions; fresh reads.                      *)
(* ------------------------------------------------------------------------- *)

let RH_COLD_PRICE_VALID_OF_SHARED = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (V:(real^2)view) (x:idx->idx) (s:B->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        rh_view_shared J g V x s
        ==> rh_cold_price_valid k P g V x (rh_profile_mask J s)`,
  ASM_SMT_TAC[rh_cold_price_valid; RH_COLD_PRICE_EVAL_MASK; RH_VIEW_KNOWS_COMAP_LE_CARRIER;
    RH_PRICE_MASK_COST_EQ_ZERO; RH_COLD_PRICE_PRICE; RH_VIEW_SHARED_PULL]);;

let RH_COLD_PRICE_READ_COST_FRESH = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (g:idx group) (s:B->real^2->bool) f.
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_read_cost k P g
              (rh_view_read J g (rh_view_bot (group_carrier g)) (\e. e) s)
              rh_shares_base f =
            rh_read_value (group_carrier g)
              (rh_profile_sup (rh_profile_mask J s) f) -
            rh_read_value (group_carrier g) (rh_profile_mask J s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num->bool` (X_CHOOSE_THEN `t:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_EVAL_MASK; RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY; RH_VIEW_REL_BOT;
    RH_VIEW_REL_READ; ISPEC `J:B->bool` RH_LABEL_READ_SHARES_BASE_IN; GROUP_CARRIER_NONEMPTY;
    RH_COLD_PRICE_MASK_COST_FRESH; RH_COLD_PRICE_FRESH_COST_EQ_VALUE; FINITE_UNION; FINITE_IMAGE;
    EMPTY_UNION; IMAGE_EQ_EMPTY; FORALL_IN_UNION; FORALL_IN_IMAGE; rh_read_sum_elim] THEN
  ASM_SMT_TAC[RH_PROFILE_MASK_SUM_ELIM; RH_READ_VALUE_MODULAR]);;

let RH_READ_FREE_COST_SUP_LEFT_IDEM = prove
 (`!f g:rh_profile.
        rh_profile_sup f (rh_profile_sup f g) = rh_profile_sup f g`,
  ASM_SMT_TAC[RH_PROFILE_EXT; RH_PROFILE_SUP_APPLY]);;

let RH_COLD_PRICE_FRESH_THIRD = prove
 (`!(k:A ring) (P:plane_price) (J:B->bool)
    (K:C->bool) (g:idx group) (s:B->real^2->bool) (t:C->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j))
        ==> rh_cold_price_read_cost k P g
              (rh_view_read K g
                 (rh_view_read J g (rh_view_bot (group_carrier g)) (\e. e) s)
                 rh_shares_base t)
              (\z. rh_shares_base (rh_shares_base z))
              (rh_profile_sup (rh_profile_mask J s) (rh_profile_mask K t)) =
            &0`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPEC `g:idx group` GROUP_CARRIER_NONEMPTY) THEN
  ABBREV_TAC
   `W0 = rh_view_read (J:B->bool) (g:idx group)
           (rh_view_bot (group_carrier g):(real^2)view) (\e:idx. e)
           (s:B->real^2->bool)` THEN
  MP_TAC(ISPEC `rh_profile_sup (rh_profile_mask (J:B->bool) s)
                  (rh_profile_mask (K:C->bool) t)` RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:num->bool` (X_CHOOSE_THEN `u:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `g:idx group`; `W0:(real^2)view`;
                 `rh_shares_base`; `rh_shares_base`; `K:C->bool`;
                 `t:C->real^2->bool`; `L:num->bool`; `u:num->real^2->bool`]
    RH_COLD_PRICE_READ_COST_SWAP) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `rh_cold_price_read_cost (k:A ring) P (g:idx group)
      (rh_view_read (L:num->bool) g (W0:(real^2)view) rh_shares_base u)
      (\a. rh_shares_base (rh_shares_base a))
      (rh_profile_mask (K:C->bool) (t:C->real^2->bool)) = &0`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_COLD_PRICE_VALID_EQ_ZERO; RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY;
      RH_COLD_PRICE_VALID_MONO; RH_VIEW_REL_READ; RH_LABEL_READ_SHARES_BASE_IN;
      RH_COLD_PRICE_VALID_OF_SHARED; RH_VIEW_SHARED_READ; rh_profile_le; RH_PROFILE_SUP_APPLY;
        RH_VIEW_REL_BOT];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_COLD_PRICE_READ_COST_FRESH; RH_READ_FREE_COST_SUP_LEFT_IDEM; RH_VIEW_READ_FINITE;
    RH_VIEW_READ_NONEMPTY; RH_VIEW_REL_BOT; RH_VIEW_REL_READ; RH_LABEL_READ_SHARES_BASE_IN]);;

(* ------------------------------------------------------------------------- *)
(* The knowledge theorem.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_READ_FREE_COST_VALID_TRANSFER = prove
 (`!(k:A ring) P (g:idx group) (h:idx group) (l:idx group)
    (V:(real^2)view) (x:idx->idx) (y:idx->idx) (z:idx->idx)
    (J:num->bool) (s:num->real^2->bool) (K:num->bool)
    (t:num->real^2->bool) f.
        rh_cold_price k P /\
        abelian_group g /\ FINITE (group_carrier g) /\
        abelian_group h /\ FINITE (group_carrier h) /\
        abelian_group l /\ FINITE (group_carrier l) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier h) /\
        (!e. e IN rh_view_carrier V ==> z e IN group_carrier l) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE K /\ ~(K = {}) /\ (!j. j IN K ==> FINITE (t j)) /\
        rh_cold_price_valid k P g V x (rh_profile_mask J s) /\
        rh_cold_price_valid k P h V y (rh_profile_mask K t) /\
        (!(W:(real^2)view) (j:idx->idx).
            FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
            (!e. e IN rh_view_carrier W ==> j e IN rh_view_carrier V) /\
            rh_view_shared J g W (\e. x (j e)) s /\
            rh_view_shared K h W (\e. y (j e)) t
            ==> rh_cold_price_valid k P l W (\e. z (j e)) f)
        ==> rh_cold_price_valid k P l V z f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [rh_cold_price_valid] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM]
    RH_VIEW_KNOWS_COMAP_LE_CARRIER)) THEN
  ABBREV_TAC `W1 = rh_view_read (J:num->bool) (g:idx group) (W:(real^2)view)
                     (\e. (x:idx->idx) ((j:idx->idx) e)) s` THEN
  ABBREV_TAC `W2 = rh_view_read (K:num->bool) (h:idx group) (W1:(real^2)view)
                     (\a. (y:idx->idx) ((j:idx->idx) (rh_shares_base a))) t` THEN
  SUBGOAL_THEN
   `FINITE (rh_view_carrier (W1:(real^2)view)) /\
    ~(rh_view_carrier W1 = {}) /\
    (!a. a IN rh_view_carrier W1
         ==> rh_shares_base a IN rh_view_carrier (W:(real^2)view)) /\
    FINITE (rh_view_carrier (W2:(real^2)view)) /\
    ~(rh_view_carrier W2 = {}) /\
    (!a. a IN rh_view_carrier W2 ==> rh_shares_base a IN rh_view_carrier W1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY; RH_VIEW_REL_READ;
     RH_LABEL_READ_SHARES_BASE_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `l:idx group`; `W:(real^2)view`;
                 `\e. (x:idx->idx) ((j:idx->idx) e)`;
                 `\e. (z:idx->idx) ((j:idx->idx) e)`;
                 `J:num->bool`; `s:num->real^2->bool`; `f:rh_profile`]
    RH_COLD_PRICE_VALID_READ_COST_AFTER) THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_VALID_PULL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `h:idx group`; `l:idx group`; `W1:(real^2)view`;
                 `\a. (y:idx->idx) ((j:idx->idx) (rh_shares_base a))`;
                 `\a. (z:idx->idx) ((j:idx->idx) (rh_shares_base a))`;
                 `K:num->bool`; `t:num->real^2->bool`; `f:rh_profile`]
    RH_COLD_PRICE_VALID_READ_COST_AFTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN EXPAND_TAC "W1" THEN
    ASM_SIMP_TAC[RH_COLD_PRICE_VALID_READ; RH_COLD_PRICE_VALID_PULL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RH_COLD_PRICE_VALID_EQ_ZERO THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`J:num->bool`; `g:idx group`; `W1:(real^2)view`;
                   `W2:(real^2)view`;
                   `\z. (x:idx->idx) ((j:idx->idx) (rh_shares_base z))`;
                   `s:num->real^2->bool`; `rh_shares_base`]
      RH_VIEW_SHARED_PULL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RH_VIEW_SHARED_READ; RH_VIEW_REL_READ; RH_VIEW_LE_TRANS;
      RH_VIEW_COMAP_LE_READ; RH_VIEW_LE_CENTER];
    ASM_SMT_TAC[RH_VIEW_SHARED_READ]]);;

let RH_READ_FREE_COST_HOLDS = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx)
    (C:real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        rh_cell C /\ (!a. a IN C ==> rh_view_holds (rh_view_center V) a x)
        ==> rh_cold_price_valid k P g V x (rh_cell_profile C)`,
  ASM_SMT_TAC[RH_PROFILE_SPAN_VERTICES; RH_READ_BASELINE_MASK_SING; RH_COLD_PRICE_VALID_OF_SHARED;
    FINITE_SING; RH_CELL_FINITE_VERTICES; RH_VIEW_SHARED_SINGLE; rh_view_holds_on;
    RH_CELL_VERTICES_SUBSET]);;

let RH_READ_FREE_COST_CONST = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) c f.
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        c IN group_carrier g
        ==> rh_cold_price_valid k P g V (\e. c) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (X_CHOOSE_THEN `s:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MEMBER_NOT_EMPTY; RH_COLD_PRICE_VALID_OF_SHARED; RH_VIEW_SHARED_SINGLE;
    rh_view_holds_on; RH_VIEW_HOLDS_CONST]);;

let RH_READ_FREE_COST_MAP = prove
 (`!(k:A ring) P (g:idx group) (h:idx group) (V:(real^2)view)
    (x:idx->idx) f (m:idx->idx).
        rh_cold_price k P /\
        abelian_group g /\ FINITE (group_carrier g) /\
        abelian_group h /\ FINITE (group_carrier h) /\
        group_homomorphism (g,h) m /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        rh_cold_price_valid k P g V x f
        ==> rh_cold_price_valid k P h V (\e. m (x e)) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (X_CHOOSE_THEN `s:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (V:(real^2)view)
                    ==> (m:idx->idx) ((x:idx->idx) e) IN group_carrier h`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC RH_READ_FREE_COST_VALID_TRANSFER THEN
  MAP_EVERY EXISTS_TAC
   [`g:idx group`; `g:idx group`; `x:idx->idx`; `x:idx->idx`; `J:num->bool`;
    `s:num->real^2->bool`; `J:num->bool`; `s:num->real^2->bool`] THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_VALID_OF_SHARED; RH_VIEW_SHARED_MAP]);;

let RH_READ_FREE_COST_ADD = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) (y:idx->idx)
    f.
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier g) /\
        rh_cold_price_valid k P g V x f /\ rh_cold_price_valid k P g V y f
        ==> rh_cold_price_valid k P g V (\e. group_mul g (x e) (y e)) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (X_CHOOSE_THEN `s:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC RH_READ_FREE_COST_VALID_TRANSFER THEN
  MAP_EVERY EXISTS_TAC
   [`g:idx group`; `g:idx group`; `x:idx->idx`; `y:idx->idx`; `J:num->bool`;
    `s:num->real^2->bool`; `J:num->bool`; `s:num->real^2->bool`] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_COLD_PRICE_VALID_OF_SHARED THEN
  ASM_SIMP_TAC[GROUP_MUL; RH_VIEW_SHARED_ADD]);;

let RH_READ_FREE_COST_BIADD = prove
 (`!(k:A ring) P (g:idx group) (h:idx group) (l:idx group)
    (V:(real^2)view) (x:idx->idx) (y:idx->idx) f f' (m:idx->idx->idx).
        rh_cold_price k P /\
        abelian_group g /\ FINITE (group_carrier g) /\
        abelian_group h /\ FINITE (group_carrier h) /\
        abelian_group l /\ FINITE (group_carrier l) /\
        (!a. a IN group_carrier g ==> group_homomorphism (h,l) (m a)) /\
        (!b. b IN group_carrier h ==> group_homomorphism (g,l) (\a. m a b)) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier h) /\
        rh_cold_price_valid k P g V x f /\ rh_cold_price_valid k P h V y f'
        ==> ?f''. rh_cold_price_valid k P l V (\e. m (x e) (y e)) f'' /\
                  !z:real^2. ?z1 z2. z = z1 + z2 /\
                       rh_profile_fun f z1 + rh_profile_fun f' z2 <=
                       rh_profile_fun f'' z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (X_CHOOSE_THEN `s:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPEC `f':rh_profile` RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num->bool` (X_CHOOSE_THEN `t:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `!e. e IN rh_view_carrier (V:(real^2)view)
        ==> (m:idx->idx->idx) ((x:idx->idx) e) ((y:idx->idx) e) IN
            group_carrier (l:idx group)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE ((J:num->bool) CROSS (K:num->bool)) /\ ~(J CROSS K = {}) /\
    (!p. p IN J CROSS K
         ==> FINITE (rh_inter_mask (s:num->real^2->bool)
                       (t:num->real^2->bool) p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_CROSS; CROSS_EQ_EMPTY; IN_CROSS; rh_inter_mask; RH_CELL_FINITE_VERTICES;
     RH_CELL_INF; RH_CELL_HULL];
    ALL_TAC] THEN
  EXISTS_TAC `rh_profile_mask ((J:num->bool) CROSS (K:num->bool))
                (rh_inter_mask (s:num->real^2->bool) (t:num->real^2->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_READ_FREE_COST_VALID_TRANSFER THEN
    MAP_EVERY EXISTS_TAC
     [`g:idx group`; `h:idx group`; `x:idx->idx`; `y:idx->idx`; `J:num->bool`;
      `s:num->real^2->bool`; `K:num->bool`; `t:num->real^2->bool`] THEN
    ASM_SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_COLD_PRICE_VALID_OF_SHARED THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`J:num->bool`; `K:num->bool`; `g:idx group`;
                   `h:idx group`; `l:idx group`; `W:(real^2)view`;
                   `\e. (x:idx->idx) ((j:idx->idx) e)`;
                   `\e. (y:idx->idx) ((j:idx->idx) e)`;
                   `s:num->real^2->bool`; `t:num->real^2->bool`;
                   `m:idx->idx->idx`] RH_VIEW_SHARED_BIADD) THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RH_INTER_MASK_ATTAINED]]);;

let RH_READ_FREE_COST_SUP = prove
 (`!(k:A ring) P (g:idx group) q n (V:(real^2)view) (x:idx->idx) f f'.
        rh_cold_price k P /\ prime q /\ ring_char k = q /\
        g isomorphic_group integer_mod_group (q EXP n) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        rh_cold_price_valid k P g V x f /\ rh_cold_price_valid k P g V x f'
        ==> rh_cold_price_valid k P g V x (rh_profile_sup f f')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group (g:idx group) /\ FINITE (group_carrier g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_ABELIANNESS; ISOMORPHIC_GROUP_FINITENESS;
     ABELIAN_INTEGER_MOD_GROUP; FINITE_INTEGER_MOD_GROUP; EXP_EQ_0; PRIME_0];
    ALL_TAC] THEN
  ASSUME_TAC(ISPEC `g:idx group` GROUP_CARRIER_NONEMPTY) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (X_CHOOSE_THEN `s:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPEC `f':rh_profile` RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num->bool` (X_CHOOSE_THEN `t:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  GEN_REWRITE_TAC I [rh_cold_price_valid] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM]
    RH_VIEW_KNOWS_COMAP_LE_CARRIER)) THEN
  ABBREV_TAC `W1 = rh_view_read (J:num->bool) (g:idx group) (W:(real^2)view)
                     (\e. (x:idx->idx) ((j:idx->idx) e)) s` THEN
  ABBREV_TAC `W2 = rh_view_read (K:num->bool) (g:idx group) (W1:(real^2)view)
                     (\a. (x:idx->idx) ((j:idx->idx) (rh_shares_base a))) t` THEN
  ABBREV_TAC
   `F2 = rh_view_read (K:num->bool) (g:idx group)
           (rh_view_read (J:num->bool) g
              (rh_view_bot (group_carrier g):(real^2)view) (\e:idx. e)
              (s:num->real^2->bool))
           rh_shares_base (t:num->real^2->bool)` THEN
  SUBGOAL_THEN
   `FINITE (rh_view_carrier (W1:(real^2)view)) /\
    ~(rh_view_carrier W1 = {}) /\
    (!a. a IN rh_view_carrier W1
         ==> rh_shares_base a IN rh_view_carrier (W:(real^2)view)) /\
    FINITE (rh_view_carrier (W2:(real^2)view)) /\
    ~(rh_view_carrier W2 = {}) /\
    (!z. z IN rh_view_carrier W2
         ==> (x:idx->idx) ((j:idx->idx) (rh_shares_base (rh_shares_base z))) IN
             group_carrier (g:idx group)) /\
    FINITE (rh_view_carrier (F2:(real^2)view)) /\
    ~(rh_view_carrier F2 = {}) /\
    (!z. z IN rh_view_carrier F2
         ==> rh_shares_base (rh_shares_base z) IN group_carrier g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY; RH_VIEW_REL_READ;
     RH_VIEW_REL_BOT; RH_LABEL_READ_SHARES_BASE_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `g:idx group`; `W:(real^2)view`;
                 `\e. (x:idx->idx) ((j:idx->idx) e)`;
                 `\e. (x:idx->idx) ((j:idx->idx) e)`;
                 `J:num->bool`; `s:num->real^2->bool`;
                 `rh_profile_sup (rh_profile_mask (J:num->bool) s)
                                 (rh_profile_mask (K:num->bool) t)`]
    RH_COLD_PRICE_VALID_READ_COST_AFTER) THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_VALID_PULL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `g:idx group`; `W1:(real^2)view`;
                 `\a. (x:idx->idx) ((j:idx->idx) (rh_shares_base a))`;
                 `\a. (x:idx->idx) ((j:idx->idx) (rh_shares_base a))`;
                 `K:num->bool`; `t:num->real^2->bool`;
                 `rh_profile_sup (rh_profile_mask (J:num->bool) s)
                                 (rh_profile_mask (K:num->bool) t)`]
    RH_COLD_PRICE_VALID_READ_COST_AFTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN EXPAND_TAC "W1" THEN
    ASM_SIMP_TAC[RH_COLD_PRICE_VALID_READ; RH_COLD_PRICE_VALID_PULL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `rh_profile_sup (rh_profile_mask (J:num->bool) s)
                    (rh_profile_mask (K:num->bool) t)` RH_PROFILE_EXISTS_MASK) THEN
    DISCH_THEN(X_CHOOSE_THEN `L:num->bool` (X_CHOOSE_THEN
      `u:num->real^2->bool` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RH_COLD_PRICE_EVAL_MASK] THEN
    MAP_EVERY EXPAND_TAC ["W2"; "W1"] THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `P:plane_price`; `q:num`;
      `n:num`; `g:idx group`; `W:(real^2)view`;
      `\e. (x:idx->idx) ((j:idx->idx) e)`; `J:num->bool`; `K:num->bool`;
      `L:num->bool`; `s:num->real^2->bool`; `t:num->real^2->bool`;
      `u:num->real^2->bool`] RH_PRICE_MASK_COST_MARGINAL)) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SMT_TAC[RH_COLD_PRICE_EVAL_MASK; RH_COLD_PRICE_FRESH_THIRD];
    ASM_SIMP_TAC[RH_COLD_PRICE_READ_COST_NONNEG]]);;

(* ------------------------------------------------------------------------- *)
(* The read-knowledge rules once more (index sets of any type).              *)
(* ------------------------------------------------------------------------- *)

let RH_COLD_PRICE_VALID_OF_READ = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx)
    (J:B->bool) (s:B->real^2->bool).
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_cold_price_valid k P g (rh_view_read J g V x s)
              (\z. x (rh_shares_base z)) (rh_profile_mask J s)`,
  ASM_SMT_TAC[RH_COLD_PRICE_VALID_OF_SHARED; RH_VIEW_SHARED_READ; RH_VIEW_REL_READ;
    RH_LABEL_READ_SHARES_BASE_IN]);;

let RH_COLD_PRICE_VALID_NEG = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) f.
        rh_cold_price k P /\ abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        rh_cold_price_valid k P g V x f
        ==> rh_cold_price_valid k P g V (\e. group_inv g (x e)) f`,
  ASM_SMT_TAC[RH_READ_FREE_COST_MAP; ABELIAN_GROUP_HOMOMORPHISM_INVERSION]);;

(* ------------------------------------------------------------------------- *)
(* Translating a signal by a known value (see                                *)
(* RH/rh_read_cost_comparison.ml).                                           *)
(* ------------------------------------------------------------------------- *)

let RH_READ_COST_COMPARISON_LE_OF_SUB_VALID = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) (y:idx->idx)
    f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier g) /\
        rh_cold_price_valid k P g V (\e. group_div g (x e) (y e)) f
        ==> rh_cold_price_read_cost k P g V x f <=
            rh_cold_price_read_cost k P g V y f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PROFILE_EXISTS_MASK) THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (X_CHOOSE_THEN `s:num->real^2->bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:plane_price`;
                 `g:idx group`; `g:idx group`; `V:(real^2)view`;
                 `y:idx->idx`; `x:idx->idx`; `J:num->bool`;
                 `s:num->real^2->bool`; `rh_profile_mask (J:num->bool) s`]
    RH_COLD_PRICE_READ_COST_LE_ADD_AFTER) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b = &0 ==> a <= c + b ==> a <= c`) THEN
  ASSUME_TAC(ISPEC `J:num->bool` RH_LABEL_READ_SHARES_BASE_IN) THEN
  MATCH_MP_TAC RH_COLD_PRICE_VALID_EQ_ZERO THEN
  ASM_SIMP_TAC[RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY] THEN
  MATCH_MP_TAC RH_READ_COST_COMPARISON_VALID_CONGR THEN
  EXISTS_TAC
   `\z. group_mul (g:idx group)
          (group_div g ((x:idx->idx) (rh_shares_base z))
                       ((y:idx->idx) (rh_shares_base z)))
          (y (rh_shares_base z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_READ_FREE_COST_ADD THEN
    ASM_SIMP_TAC[GROUP_DIV; RH_VIEW_REL_READ; RH_COLD_PRICE_VALID_READ;
      RH_COLD_PRICE_VALID_OF_READ];
    ASM_SIMP_TAC[RH_READ_COST_COMPARISON_DIV_MUL; RH_VIEW_REL_READ]]);;

let RH_COLD_PRICE_READ_COST_EQ_OF_SUB_VALID = prove
 (`!(k:A ring) P (g:idx group) (V:(real^2)view) (x:idx->idx) (y:idx->idx)
    f.
        rh_cold_price k P /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier g) /\
        (!e. e IN rh_view_carrier V ==> y e IN group_carrier g) /\
        rh_cold_price_valid k P g V (\e. group_div g (x e) (y e)) f
        ==> rh_cold_price_read_cost k P g V x f =
            rh_cold_price_read_cost k P g V y f`,
  ASM_SMT_TAC[REAL_LE_ANTISYM; RH_READ_COST_COMPARISON_LE_OF_SUB_VALID;
    RH_READ_COST_COMPARISON_VALID_CONGR; RH_COLD_PRICE_VALID_NEG; GROUP_DIV;
    RH_READ_COST_COMPARISON_INV_DIV]);;
