(* ========================================================================= *)
(* Preservation of read costs. Reading a signal x extends a state S to the   *)
(* state of shares of x (rh_view_read J g S x s); along an extension f the   *)
(* two reads form a square (the labels with additive shares of an old        *)
(* signal in a new state are a pullback), so the mask cost, and by the       *)
(* finite read law the read cost, changes by at most the birth error.        *)
(*                                                                           *)
(*   RH_BIRTH_STATE_READ     the read of a state is a state                  *)
(*   RH_BIRTH_READ_HOM       the extension of S to its read                  *)
(*   RH_BIRTH_HOM_READ       the extension that f gives between the reads    *)
(*   RH_BIRTH_SQUARE_READ    the square of the two reads                     *)
(*   RH_BIRTH_BORN_MASK      a birth with error e changes the mask cost by   *)
(*                           at most e                                       *)
(*   RH_BIRTH_BORN_READ      the same for the read cost                      *)
(*   RH_BIRTH_READ_BORN_SYM  rh_birth_born is symmetric in its phantom types *)
(*   internal: RH_BIRTH_READ_SHARES_PAIR, RH_BIRTH_READ_BORN_TYPING          *)
(*                                                                           *)
(* Encoding (states, extensions, squares and rh_birth_born of                *)
(* RH/rh_resonance_birth_defs.ml; reads of RH/rh_label_read.ml and           *)
(* RH/rh_label_read_equiv.ml, read costs of RH/rh_read_cost.ml; the          *)
(* conventions for the finite read law are set out in                        *)
(* RH/rh_read_finite_read.ml).                                               *)
(* - The read of a state and the two extensions need no new constants: the   *)
(*   read of S is the view rh_view_read J g S x s (its carrier is the set    *)
(*   of shares rh_shares J g (rh_view_carrier S) x), the extension of S to   *)
(*   its read is the projection rh_shares_base, and the extension between    *)
(*   the reads of S and Tv is the projection rh_shares_map_base f (a share   *)
(*   maps to the share with base f of its base and the same parts). The      *)
(*   theorems state that they are states and extensions.                     *)
(* - The index set is a set J:B->bool (FINITE, nonempty), the group is       *)
(*   g:idx group with abelian_group g and FINITE (group_carrier g), the      *)
(*   signal is x:idx->idx mapping the carrier of S into the group, the sets  *)
(*   s i are FINITE for i in J. The signal on Tv is the composition x o f.   *)
(* - rh_birth_born has two phantom coefficient types (kty:K->bool)           *)
(*   (lty:L->bool); RH_BIRTH_BORN_MASK and RH_BIRTH_BORN_READ are stated     *)
(*   for cold prices over fields on the first type K; RH_BIRTH_READ_BORN_SYM *)
(*   swaps the two types for prices on the second. The finite read law is    *)
(*   no hypothesis: the proof of RH_BIRTH_BORN_READ cites                    *)
(*   RH_COLD_PRICE_READ_COST_MASK, one of its rules as a theorem of          *)
(*   RH/rh_read_cost_bounds.ml, at the field type K of the price; the        *)
(*   profile is pf:rh_profile.                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_resonance_birth_square.ml";;
needs "RH/rh_read_representation.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reading in a state.                                                       *)
(* ------------------------------------------------------------------------- *)

let RH_BIRTH_STATE_READ = prove
 (`!(J:B->bool) (g:idx group) (S:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        rh_birth_state S /\ abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        (!e. e IN rh_view_carrier S ==> x e IN group_carrier g)
        ==> rh_birth_state (rh_view_read J g S x s)`,
  ASM_SMT_TAC[rh_birth_state; RH_VIEW_READ_FINITE; RH_VIEW_READ_NONEMPTY]);;

let RH_BIRTH_READ_HOM = prove
 (`!(J:B->bool) (g:idx group) (S:(real^2)view) (x:idx->idx)
    (s:B->real^2->bool).
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_birth_hom S (rh_view_read J g S x s) rh_shares_base`,
  ASM_SMT_TAC[RH_VIEW_REL_READ; rh_birth_hom; rh_view_le; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_CENTER; RH_LABEL_READ_SHARES_BASE_IN]);;

let RH_BIRTH_HOM_READ = prove
 (`!(J:B->bool) (g:idx group) (S:(real^2)view) (Tv:(real^2)view)
    (f:idx->idx) (x:idx->idx) (s:B->real^2->bool).
        rh_birth_hom S Tv f /\ FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_birth_hom (rh_view_read J g S x s)
                         (rh_view_read J g Tv (x o f) s)
                         (rh_shares_map_base f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_birth_hom; rh_view_le; RH_VIEW_REL_COMAP;
    RH_VIEW_REL_CENTER] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `S:(real^2)view`; `x:idx->idx`;
                 `s:B->real^2->bool`] RH_VIEW_REL_READ) THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `Tv:(real^2)view`;
                 `(x:idx->idx) o (f:idx->idx)`; `s:B->real^2->bool`]
                RH_VIEW_REL_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. z IN rh_shares (J:B->bool) (g:idx group)
               (rh_view_carrier (Tv:(real^2)view))
               ((x:idx->idx) o (f:idx->idx))
        ==> rh_shares_map_base f z IN
            rh_shares J g (rh_view_carrier (S:(real^2)view)) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_SHARES_MAP_BASE_IN THEN
    EXISTS_TAC `rh_view_carrier (Tv:(real^2)view)` THEN
    ASM_REWRITE_TAC[GSYM o_DEF];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RH_SHARES_MAP_BASE_BASE; RH_SHARES_MAP_BASE_PART]);;

let RH_BIRTH_READ_SHARES_PAIR = prove
 (`!(J:B->bool) (g:idx group) E F (x:idx->idx) (f:idx->idx) a b.
        FINITE J /\ a IN F /\ b IN rh_shares J g E x /\
        f a = rh_shares_base b
        ==> ixpair a (ixsnd b) IN rh_shares J g F (x o f) /\
            rh_shares_base (ixpair a (ixsnd b)) = a /\
            rh_shares_map_base f (ixpair a (ixsnd b)) = b`,
  ASM_SMT_TAC[RH_SHARES_PART_ETA; TR_BASIC_IXPAIR; rh_shares_base; RH_SHARES_IN;
    o_THM; rh_shares_map_base]);;

let RH_BIRTH_SQUARE_READ = prove
 (`!(J:B->bool) (g:idx group) (S:(real^2)view) (Tv:(real^2)view)
    (f:idx->idx) (x:idx->idx) (s:B->real^2->bool).
        rh_birth_state S /\ rh_birth_state Tv /\ rh_birth_hom S Tv f /\
        abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        (!e. e IN rh_view_carrier S ==> x e IN group_carrier g)
        ==> rh_birth_square S Tv (rh_view_read J g S x s)
                             (rh_view_read J g Tv (x o f) s)
                             f rh_shares_base rh_shares_base
                             (rh_shares_map_base f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (Tv:(real^2)view)
                    ==> ((x:idx->idx) o (f:idx->idx)) e IN
                        group_carrier (g:idx group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[rh_birth_hom]; ALL_TAC] THEN
  ASM_SIMP_TAC[rh_birth_square; RH_BIRTH_STATE_READ; RH_BIRTH_READ_HOM;
    RH_BIRTH_HOM_READ; RH_SHARES_MAP_BASE_BASE] THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `S:(real^2)view`; `x:idx->idx`;
                 `s:B->real^2->bool`] RH_VIEW_REL_READ) THEN
  MP_TAC(ISPECL [`J:B->bool`; `g:idx group`; `Tv:(real^2)view`;
                 `(x:idx->idx) o (f:idx->idx)`; `s:B->real^2->bool`]
                RH_VIEW_REL_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:idx`; `b:idx`] THEN STRIP_TAC THEN
    EXISTS_TAC `ixpair a (ixsnd b)` THEN
    ASM_SIMP_TAC[RH_BIRTH_READ_SHARES_PAIR];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:real^2`; `a:idx`; `b:idx`] THEN
  ASM_REWRITE_TAC[RH_VIEW_REL_CENTER; RH_SHARES_MAP_BASE_BASE;
                  RH_SHARES_MAP_BASE_PART] THEN
  ASM_SMT_TAC[RH_SHARES_EXT]);;

(* ------------------------------------------------------------------------- *)
(* Births change mask costs and read costs by at most the birth error.       *)
(* ------------------------------------------------------------------------- *)

let RH_BIRTH_READ_BORN_SYM = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (f:idx->idx) (e:real)
    (kty:K->bool) (lty:L->bool).
        rh_birth_born S Tv f e kty lty <=> rh_birth_born S Tv f e lty kty`,
  REWRITE_TAC[rh_birth_born; rh_birth_nominal] THEN SMT_TAC[]);;

let RH_BIRTH_BORN_MASK = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (f:idx->idx) (e:real)
    (kty:K->bool) (lty:L->bool) (k:K ring)
    (P:(real^2)layout->(idx->K)->real option)
    (J:B->bool) (g:idx group) (x:idx->idx) (s:B->real^2->bool).
        rh_birth_born S Tv f e kty lty /\ rh_cold_price k P /\
        abelian_group g /\ FINITE (group_carrier g) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        (!y. y IN rh_view_carrier S ==> x y IN group_carrier g)
        ==> abs(rh_price_mask_cost k P J g Tv (x o f) s -
                rh_price_mask_cost k P J g S x s) <= e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_birth_born] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:real`))))) STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_BIRTH_NOMINAL_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[rh_birth_increment] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`k:K ring`; `P:(real^2)layout->(idx->K)->real option`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`rh_view_read (J:B->bool) (g:idx group) (S:(real^2)view) x
                  (s:B->real^2->bool)`;
    `rh_view_read (J:B->bool) (g:idx group) (Tv:(real^2)view)
                  ((x:idx->idx) o (f:idx->idx)) (s:B->real^2->bool)`;
    `rh_shares_base`; `rh_shares_base`; `rh_shares_map_base f`] o
   REWRITE_RULE[rh_birth_nominal]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RH_BIRTH_SQUARE_READ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[rh_birth_increment] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`k:K ring`; `P:(real^2)layout->(idx->K)->real option`]) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL; rh_price_mask_cost] THEN
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

let RH_BIRTH_READ_BORN_TYPING = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (f:idx->idx) (e:real)
    (kty:K->bool) (lty:L->bool).
        rh_birth_born S Tv f e kty lty
        ==> rh_birth_state S /\ rh_birth_state Tv /\
            (!y. y IN rh_view_carrier Tv ==> f y IN rh_view_carrier S)`,
  REWRITE_TAC[rh_birth_born; rh_birth_hom] THEN MESON_TAC[]);;

let RH_BIRTH_BORN_READ = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) (f:idx->idx) (e:real)
    (kty:K->bool) (lty:L->bool) (k:K ring)
    (P:(real^2)layout->(idx->K)->real option)
    (g:idx group) (x:idx->idx) (pf:rh_profile).
        rh_birth_born S Tv f e kty lty /\ rh_cold_price k P /\
        abelian_group g /\ FINITE (group_carrier g) /\
        (!y. y IN rh_view_carrier S ==> x y IN group_carrier g)
        ==> abs(rh_cold_price_read_cost k P g Tv (x o f) pf -
                rh_cold_price_read_cost k P g S x pf) <= e`,
  ASM_SMT_TAC[RH_PROFILE_EXISTS_MASK; rh_birth_state; RH_BIRTH_READ_BORN_TYPING;
    o_THM; RH_COLD_PRICE_READ_COST_MASK; RH_BIRTH_BORN_MASK]);;
