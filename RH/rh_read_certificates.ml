(* ========================================================================= *)
(* The knowledge rules (free knowledge of a signal on a profile) and their   *)
(* calculus: weakening, sums, products, recovery of a summand, change of     *)
(* context.                                                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Views are those of Tensor/rh_price_view_defs.ml with sites in the      *)
(*    plane, V:(real^2)view; the labels are the elements of the carrier of   *)
(*    V. That a signal holds is rh_view_holds of RH/rh_label_holds.ml. A     *)
(*    signal is a function x:idx->A used on the carrier of V; profiles are   *)
(*    real^2->real.                                                          *)
(*  - The signals take values in abelian groups, and the rules for maps and  *)
(*    bilinear maps change the group. A HOL inductive definition cannot      *)
(*    quantify over types inside its rules, so the predicate                 *)
(*    rh_view_knows V q G x f is polymorphic in the carrier type A of the    *)
(*    group G:A group (Library/grouptheory.ml, abelian groups written with   *)
(*    group_mul, group_id, group_inv), and inside one derivation all groups  *)
(*    live on the same type A. The rules are, in the order of                *)
(*    RH_VIEW_KNOWS_RULES:                                                   *)
(*      RH_VIEW_KNOWS_ZERO, _OF_HOLDS, _WEAKEN_HOMOGENEOUS, _ADD, _NEG,      *)
(*      _MAP (u a group homomorphism from a FINITE group), _BILINEAR (u      *)
(*      biadditive on two FINITE groups: u a and (\a. u a b)                 *)
(*      homomorphisms), _SUP (for any group isomorphic to                    *)
(*      integer_mod_group (q EXP n)),                                        *)
(*    and _CONGR (only the values on the carrier of V matter). The rule      *)
(*    _OF_HOLDS asks the signal to take values in the group on the carrier,  *)
(*    so every known signal does (RH_VIEW_KNOWS_IN_CARRIER).                 *)
(*    For a finite group every group in a derivation is finite (the children *)
(*    of map and bilinear nodes are finite by the rules, the other rules     *)
(*    keep the group), so derivations transport to any infinite type: the    *)
(*    map rule across types is RH_VIEW_KNOWS_MAP_ANY (target type B with     *)
(*    INFINITE(:B)); RH_VIEW_KNOWS_INDUCT is the rule induction on one type. *)
(*  - Finite sums are group_sum; x - y is group_div. A finite ring is a ring *)
(*    r:A ring with FINITE carrier, used through ring_additive_group r       *)
(*    (Library/ring_groups.ml); HOL rings are commutative.                   *)
(*  - RH_VIEW_KNOWS_PI (signals with values in a product of groups) is       *)
(*    stated for a finite index set J and product_group J G (whose elements  *)
(*    are EXTENSIONAL on J), with INFINITE(:A) for the transport.            *)
(*  - The pullback of V along t is rh_view_comap Y V t with Y the carrier    *)
(*    of the new view; the order of views is rh_view_le V W; the center of   *)
(*    W is rh_view_center W.                                                 *)
(*  - RH_VIEW_KNOWS_RECOVER is over a finite set J (sums are group_sum over  *)
(*    J).                                                                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 40 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "RH/rh_label_holds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The knowledge rules.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_KNOWS_RULES,RH_VIEW_KNOWS_INDUCT,RH_VIEW_KNOWS_CASES =
  new_inductive_definition
 `(!(V:(real^2)view) q (G:A group) x (f:real^2->real).
      abelian_group G /\
      (!e. e IN rh_view_carrier V ==> x e = group_id G)
      ==> rh_view_knows V q G x f) /\
  (!(V:(real^2)view) q (G:A group) x (f:real^2->real) (s:real^2->bool).
      abelian_group G /\
      (!e. e IN rh_view_carrier V ==> x e IN group_carrier G) /\
      FINITE s /\
      (!a. a IN s ==> rh_view_holds (rh_view_center V) a x) /\
      (!P. f P <= &0 \/ ?a. a IN s /\ f P <= a dot P)
      ==> rh_view_knows V q G x f) /\
  (!(V:(real^2)view) q (G:A group) x (f:real^2->real) g.
      rh_view_knows V q G x f /\
      (!P. g P <= &0 \/ ?t. &0 < t /\ t * g P <= f (t % P))
      ==> rh_view_knows V q G x g) /\
  (!(V:(real^2)view) q (G:A group) x y (f:real^2->real).
      rh_view_knows V q G x f /\ rh_view_knows V q G y f
      ==> rh_view_knows V q G (\e. group_mul G (x e) (y e)) f) /\
  (!(V:(real^2)view) q (G:A group) x (f:real^2->real).
      rh_view_knows V q G x f
      ==> rh_view_knows V q G (\e. group_inv G (x e)) f) /\
  (!(V:(real^2)view) q (G:A group) (H:A group) x (u:A->A) (f:real^2->real).
      FINITE (group_carrier G) /\ abelian_group H /\
      group_homomorphism (G,H) u /\ rh_view_knows V q G x f
      ==> rh_view_knows V q H (\e. u (x e)) f) /\
  (!(V:(real^2)view) q (G:A group) (H:A group) (M:A group) x y (u:A->A->A)
    (f:real^2->real) g h.
      FINITE (group_carrier G) /\ FINITE (group_carrier H) /\
      abelian_group M /\
      (!a. a IN group_carrier G ==> group_homomorphism (H,M) (u a)) /\
      (!b. b IN group_carrier H ==> group_homomorphism (G,M) (\a. u a b)) /\
      rh_view_knows V q G x f /\ rh_view_knows V q H y g /\
      (!P Q. h (P + Q) <= f P + g Q)
      ==> rh_view_knows V q M (\e. u (x e) (y e)) h) /\
  (!(V:(real^2)view) q (G:A group) (n:num) x (f:real^2->real) g.
      G isomorphic_group integer_mod_group (q EXP n) /\
      rh_view_knows V q G x f /\ rh_view_knows V q G x g
      ==> rh_view_knows V q G x (\P. max (f P) (g P))) /\
  (!(V:(real^2)view) q (G:A group) x y (f:real^2->real).
      rh_view_knows V q G x f /\
      (!e. e IN rh_view_carrier V ==> x e = y e)
      ==> rh_view_knows V q G y f)`;;

let RH_VIEW_KNOWS_ZERO = prove
 (`!(V:(real^2)view) q (G:A group) (f:real^2->real).
        abelian_group G ==> rh_view_knows V q G (\e. group_id G) f`,
  ASM_SIMP_TAC[RH_VIEW_KNOWS_RULES]);;

let RH_VIEW_KNOWS_OF_HOLDS = prove
 (`!(V:(real^2)view) q (G:A group) x (f:real^2->real) (s:real^2->bool).
        abelian_group G /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier G) /\
        FINITE s /\
        (!a. a IN s ==> rh_view_holds (rh_view_center V) a x) /\
        (!P. f P <= &0 \/ ?a. a IN s /\ f P <= a dot P)
        ==> rh_view_knows V q G x f`,
  MATCH_ACCEPT_TAC(el 1 (CONJUNCTS RH_VIEW_KNOWS_RULES)));;

let RH_VIEW_KNOWS_WEAKEN_HOMOGENEOUS = prove
 (`!(V:(real^2)view) q (G:A group) x (f:real^2->real) g.
        rh_view_knows V q G x f /\
        (!P. g P <= &0 \/ ?t. &0 < t /\ t * g P <= f (t % P))
        ==> rh_view_knows V q G x g`,
  MATCH_ACCEPT_TAC(el 2 (CONJUNCTS RH_VIEW_KNOWS_RULES)));;

let RH_VIEW_KNOWS_ADD = prove
 (`!(V:(real^2)view) q (G:A group) x y (f:real^2->real).
        rh_view_knows V q G x f /\ rh_view_knows V q G y f
        ==> rh_view_knows V q G (\e. group_mul G (x e) (y e)) f`,
  MATCH_ACCEPT_TAC(el 3 (CONJUNCTS RH_VIEW_KNOWS_RULES)));;

let RH_VIEW_KNOWS_NEG = prove
 (`!(V:(real^2)view) q (G:A group) x (f:real^2->real).
        rh_view_knows V q G x f
        ==> rh_view_knows V q G (\e. group_inv G (x e)) f`,
  MATCH_ACCEPT_TAC(el 4 (CONJUNCTS RH_VIEW_KNOWS_RULES)));;

let RH_VIEW_KNOWS_MAP = prove
 (`!(V:(real^2)view) q (G:A group) (H:A group) x (u:A->A) (f:real^2->real).
        FINITE (group_carrier G) /\ abelian_group H /\
        group_homomorphism (G,H) u /\ rh_view_knows V q G x f
        ==> rh_view_knows V q H (\e. u (x e)) f`,
  MATCH_ACCEPT_TAC(el 5 (CONJUNCTS RH_VIEW_KNOWS_RULES)));;

let RH_VIEW_KNOWS_BILINEAR = prove
 (`!(V:(real^2)view) q (G:A group) (H:A group) (M:A group) x y (u:A->A->A)
    (f:real^2->real) g h.
        FINITE (group_carrier G) /\ FINITE (group_carrier H) /\
        abelian_group M /\
        (!a. a IN group_carrier G ==> group_homomorphism (H,M) (u a)) /\
        (!b. b IN group_carrier H ==> group_homomorphism (G,M) (\a. u a b)) /\
        rh_view_knows V q G x f /\ rh_view_knows V q H y g /\
        (!P Q. h (P + Q) <= f P + g Q)
        ==> rh_view_knows V q M (\e. u (x e) (y e)) h`,
  MATCH_ACCEPT_TAC(el 6 (CONJUNCTS RH_VIEW_KNOWS_RULES)));;

let RH_VIEW_KNOWS_SUP = prove
 (`!(V:(real^2)view) q (G:A group) (n:num) x (f:real^2->real) g.
        G isomorphic_group integer_mod_group (q EXP n) /\
        rh_view_knows V q G x f /\ rh_view_knows V q G x g
        ==> rh_view_knows V q G x (\P. max (f P) (g P))`,
  MATCH_ACCEPT_TAC(el 7 (CONJUNCTS RH_VIEW_KNOWS_RULES)));;

let RH_VIEW_KNOWS_CONGR = prove
 (`!(V:(real^2)view) q (G:A group) x y (f:real^2->real).
        rh_view_knows V q G x f /\
        (!e. e IN rh_view_carrier V ==> x e = y e)
        ==> rh_view_knows V q G y f`,
  MATCH_ACCEPT_TAC(el 8 (CONJUNCTS RH_VIEW_KNOWS_RULES)));;

(* ------------------------------------------------------------------------- *)
(* Typing and transport across carrier types.                                *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_KNOWS_IN_CARRIER = prove
 (`!(V:(real^2)view) q (G:A group) x (f:real^2->real).
        rh_view_knows V q G x f
        ==> abelian_group G /\
            !e. e IN rh_view_carrier V ==> x e IN group_carrier G`,
  MATCH_MP_TAC RH_VIEW_KNOWS_INDUCT THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[GROUP_ID; GROUP_MUL; GROUP_INV]);;

let RH_VIEW_KNOWS_GROUP_COPY = prove
 (`!G:A group.
        FINITE(group_carrier G) /\ INFINITE(:B)
        ==> ?(G':B group) j k. group_isomorphisms (G,G') (j,k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`group_carrier (G:A group)`; `(:B)`]
    CARD_LE_FINITE_INFINITE) THEN
  ASM_SMT_TAC[CARD_LE_EQ_SUBSET; ISOMORPHIC_COPY_OF_GROUP; isomorphic_group;
    group_isomorphism]);;

let RH_VIEW_KNOWS_GROUP_COPY_FACTS = prove
 (`!(G:A group) (G':B group) j k.
        group_isomorphisms (G,G') (j,k) /\ abelian_group G /\
        FINITE(group_carrier G)
        ==> abelian_group G' /\ FINITE(group_carrier G') /\
            G' isomorphic_group G`,
  ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM; GROUP_ISOMORPHISM_IMP_ISOMORPHIC;
    ISOMORPHIC_GROUP_ABELIANNESS; ISOMORPHIC_GROUP_FINITENESS; ISOMORPHIC_GROUP_SYM]);;

let RH_VIEW_KNOWS_HOM3 = prove
 (`!(G1:A group) (G2:B group) (G3:C group) (G4:D group) f g h.
        group_homomorphism (G1,G2) f /\ group_homomorphism (G2,G3) g /\
        group_homomorphism (G3,G4) h
        ==> group_homomorphism (G1,G4) (\a. h (g (f a)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a. (h:C->D) ((g:B->C) ((f:A->B) a))) = h o g o f`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_MESON_TAC[GROUP_HOMOMORPHISM_COMPOSE]);;

let RH_VIEW_KNOWS_MAP_ANY_LEMMA = prove
 (`INFINITE(:B)
   ==> !(V:(real^2)view) q (G:A group) x (f:real^2->real).
        rh_view_knows V q G x f
        ==> FINITE (group_carrier G)
            ==> !(HB:B group) (ub:A->B).
                  abelian_group HB /\ group_homomorphism (G,HB) ub
                  ==> rh_view_knows V q HB (\e. ub (x e)) f`,
  DISCH_TAC THEN
  MATCH_MP_TAC(derive_strong_induction(RH_VIEW_KNOWS_RULES,
                                       RH_VIEW_KNOWS_INDUCT)) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP RH_VIEW_KNOWS_IN_CARRIER th)
    with Failure _ -> ALL_TAC) THENL
   [(* zero *)
    ASM_SMT_TAC[RH_VIEW_KNOWS_RULES; group_homomorphism];
    (* of_holds *)
    ASM_SMT_TAC[RH_VIEW_KNOWS_RULES; RH_VIEW_HOLDS_MAP; GROUP_HOMOMORPHISM_IN_CARRIER];
    (* weaken *)
    ASM_SMT_TAC[RH_VIEW_KNOWS_RULES];
    (* add *)
    MATCH_MP_TAC(el 8 (CONJUNCTS RH_VIEW_KNOWS_RULES)) THEN
    EXISTS_TAC `\e. group_mul (HB:B group) ((ub:A->B) ((x:idx->A) e))
                              (ub ((y:idx->A) e))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_VIEW_KNOWS_RULES];
      ASM_SMT_TAC[group_homomorphism]];
    (* neg *)
    ASM_SMT_TAC[RH_VIEW_KNOWS_RULES; group_homomorphism];
    (* map *)
    SUBGOAL_THEN `rh_view_knows V q (HB:B group)
                    (\e. ((ub:A->B) o (u:A->A)) ((x:idx->A) e))
                    (f:real^2->real)` MP_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE]; REWRITE_TAC[o_THM]];
    (* bilinear *)
    MP_TAC(SPEC_ALL RH_VIEW_KNOWS_GROUP_COPY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `G1:B group` (X_CHOOSE_THEN `j1:A->B`
      (X_CHOOSE_TAC `k1:B->A`))) THEN
    MP_TAC(ISPEC `H:A group` RH_VIEW_KNOWS_GROUP_COPY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `H1:B group` (X_CHOOSE_THEN `j2:A->B`
      (X_CHOOSE_TAC `k2:B->A`))) THEN
    MP_TAC(ISPECL [`G:A group`; `G1:B group`; `j1:A->B`; `k1:B->A`]
      RH_VIEW_KNOWS_GROUP_COPY_FACTS) THEN
    MP_TAC(ISPECL [`H:A group`; `H1:B group`; `j2:A->B`; `k2:B->A`]
      RH_VIEW_KNOWS_GROUP_COPY_FACTS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_isomorphisms]) THEN
    SUBGOAL_THEN
     `!a. a IN group_carrier (G1:B group)
          ==> group_homomorphism (H1:B group,HB:B group)
                (\b. (ub:A->B) ((u:A->A->A) ((k1:B->A) a) ((k2:B->A) b)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC RH_VIEW_KNOWS_HOM3 THEN MAP_EVERY EXISTS_TAC [`H:A group`; `M:A group`] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN group_carrier (H1:B group)
          ==> group_homomorphism (G1:B group,HB:B group)
                (\a. (ub:A->B) ((u:A->A->A) ((k1:B->A) a) ((k2:B->A) b)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G1:B group`; `G:A group`; `M:A group`; `HB:B group`;
                     `k1:B->A`; `\a. (u:A->A->A) a ((k2:B->A) b)`; `ub:A->B`]
        RH_VIEW_KNOWS_HOM3) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `rh_view_knows V q (G1:B group) (\e. (j1:A->B) ((x:idx->A) e))
                    (f:real^2->real) /\
                  rh_view_knows V q (H1:B group) (\e. (j2:A->B) ((y:idx->A) e))
                    (g:real^2->real)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(el 8 (CONJUNCTS RH_VIEW_KNOWS_RULES)) THEN
    EXISTS_TAC `\e. (ub:A->B) ((u:A->A->A) ((k1:B->A) ((j1:A->B) ((x:idx->A) e)))
                                 ((k2:B->A) ((j2:A->B) ((y:idx->A) e))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`V:(real^2)view`; `q:num`; `G1:B group`; `H1:B group`;
                     `HB:B group`; `\e. (j1:A->B) ((x:idx->A) e)`;
                     `\e. (j2:A->B) ((y:idx->A) e)`;
                     `\a b. (ub:A->B) ((u:A->A->A) ((k1:B->A) a) ((k2:B->A) b))`;
                     `f:real^2->real`; `g:real^2->real`; `h:real^2->real`]
        (el 6 (CONJUNCTS RH_VIEW_KNOWS_RULES))) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    (* sup *)
    MP_TAC(SPEC_ALL RH_VIEW_KNOWS_GROUP_COPY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `G1:B group` (X_CHOOSE_THEN `j1:A->B`
      (X_CHOOSE_TAC `k1:B->A`))) THEN
    MP_TAC(ISPECL [`G:A group`; `G1:B group`; `j1:A->B`; `k1:B->A`]
      RH_VIEW_KNOWS_GROUP_COPY_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_isomorphisms]) THEN
    MATCH_MP_TAC(el 8 (CONJUNCTS RH_VIEW_KNOWS_RULES)) THEN
    EXISTS_TAC `\e. (ub:A->B) ((k1:B->A) ((j1:A->B) ((x:idx->A) e)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`V:(real^2)view`; `q:num`; `G1:B group`; `HB:B group`;
                     `\e. (j1:A->B) ((x:idx->A) e)`; `(ub:A->B) o (k1:B->A)`;
                     `\P. max ((f:real^2->real) P) ((g:real^2->real) P)`]
        (el 5 (CONJUNCTS RH_VIEW_KNOWS_RULES))) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
      MATCH_MP_TAC(el 7 (CONJUNCTS RH_VIEW_KNOWS_RULES)) THEN
      EXISTS_TAC `n:num` THEN ASM_SMT_TAC[ISOMORPHIC_GROUP_TRANS];
      ASM_SIMP_TAC[]];
    (* congr *)
    ASM_SMT_TAC[RH_VIEW_KNOWS_RULES]]);;

let RH_VIEW_KNOWS_MAP_ANY = prove
 (`!(V:(real^2)view) q (G:A group) (H:B group) x (u:A->B) (f:real^2->real).
        INFINITE(:B) /\ FINITE (group_carrier G) /\ abelian_group H /\
        group_homomorphism (G,H) u /\ rh_view_knows V q G x f
        ==> rh_view_knows V q H (\e. u (x e)) f`,
  SMT_TAC[RH_VIEW_KNOWS_MAP_ANY_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Weakening.                                                                *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_KNOWS_WEAKEN_POS = prove
 (`!(V:(real^2)view) q (G:A group) x (f:real^2->real) g.
        rh_view_knows V q G x f /\ (!P. g P <= max (f P) (&0))
        ==> rh_view_knows V q G x g`,
  ASM_SMT_TAC[RH_VIEW_KNOWS_WEAKEN_HOMOGENEOUS; VECTOR_MUL_LID; REAL_LT_01]);;

let RH_VIEW_KNOWS_WEAKEN = prove
 (`!(V:(real^2)view) q (G:A group) x (f:real^2->real) g.
        rh_view_knows V q G x f /\ (!P. g P <= f P)
        ==> rh_view_knows V q G x g`,
  ASM_SMT_TAC[RH_VIEW_KNOWS_WEAKEN_POS]);;

let RH_VIEW_KNOWS_SUB = prove
 (`!(V:(real^2)view) q (G:A group) x y (f:real^2->real).
        rh_view_knows V q G x f /\ rh_view_knows V q G y f
        ==> rh_view_knows V q G (\e. group_div G (x e) (y e)) f`,
  ASM_SIMP_TAC[group_div; RH_VIEW_KNOWS_ADD; RH_VIEW_KNOWS_NEG]);;

let RH_VIEW_KNOWS_AT_ZERO = prove
 (`!(V:(real^2)view) q (G:A group) x.
        abelian_group G /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier G)
        ==> rh_view_knows V q G x (\P. &0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_OF_HOLDS THEN
  EXISTS_TAC `{}:real^2->bool` THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; REAL_LE_REFL]);;

let RH_VIEW_KNOWS_OF_HOLDS_SINGLE = prove
 (`!(V:(real^2)view) q (G:A group) x (a:real^2).
        abelian_group G /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier G) /\
        rh_view_holds (rh_view_center V) a x
        ==> rh_view_knows V q G x (\P. max (a dot P) (&0))`,
  ASM_SMT_TAC[RH_VIEW_KNOWS_OF_HOLDS; FINITE_SING]);;

(* ------------------------------------------------------------------------- *)
(* Sums and products.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_KNOWS_SUM = prove
 (`!(V:(real^2)view) q (G:A group) (x:K->idx->A) (s:K->bool) (f:real^2->real).
        abelian_group G /\ FINITE s /\
        (!i. i IN s ==> rh_view_knows V q G (x i) f)
        ==> rh_view_knows V q G (\e. group_sum G s (\i. x i e)) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_SUM_CLAUSES_EXISTS; RH_VIEW_KNOWS_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `\e. group_mul (G:A group) ((x:K->idx->A) i e)
                            (group_sum G s (\j. x j e))` THEN
  ASM_SIMP_TAC[RH_VIEW_KNOWS_ADD; ETA_AX; ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT;
    RH_VIEW_KNOWS_IN_CARRIER]);;

let RH_VIEW_KNOWS_INFINITE_FUN = prove
 (`INFINITE(:A) ==> INFINITE(:K->A)`,
  DISCH_TAC THEN MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC `IMAGE (\a:A. (\k:K. a)) (:A)` THEN
  ASM_SIMP_TAC[SUBSET_UNIV; INFINITE_IMAGE_INJ; FUN_EQ_THM]);;

let RH_VIEW_KNOWS_PI = prove
 (`!(V:(real^2)view) q (J:K->bool) (G:K->A group) (x:idx->K->A)
    (f:real^2->real).
        INFINITE(:A) /\ FINITE J /\
        (!i. i IN J ==> abelian_group (G i) /\ FINITE (group_carrier (G i))) /\
        (!e. e IN rh_view_carrier V ==> EXTENSIONAL J (x e)) /\
        (!i. i IN J ==> rh_view_knows V q (G i) (\e. x e i) f)
        ==> rh_view_knows V q (product_group J G) x f`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `inj = \i (a:A). RESTRICTION (J:K->bool)
                     (\j. if j = i then a else group_id ((G:K->A group) j))` THEN
  SUBGOAL_THEN `abelian_group (product_group (J:K->bool) (G:K->A group))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABELIAN_PRODUCT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN J
                    ==> rh_view_knows V q (product_group J (G:K->A group))
                          (\e. (inj:K->A->K->A) i ((x:idx->K->A) e i)) f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_KNOWS_MAP_ANY; RH_VIEW_KNOWS_INFINITE_FUN;
     GROUP_HOMOMORPHISM_PRODUCT_INJECTION];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `\e. group_sum (product_group J (G:K->A group)) J
                    (\i. (inj:K->A->K->A) i ((x:idx->K->A) e i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_SUM THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!i. i IN J ==> (x:idx->K->A) e i IN group_carrier (G i)) /\
    (!i. i IN J ==> (inj:K->A->K->A) i (x e i) IN
                    group_carrier (product_group J G))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RH_VIEW_KNOWS_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:K` THEN
  ASM_CASES_TAC `(k:K) IN J` THENL
   [ASM_SIMP_TAC[GROUP_SUM_PRODUCT_GROUP_COMPONENT] THEN
    MP_TAC(ISPECL [`(G:K->A group) k`; `J:K->bool`; `{k:K}`;
                   `\i. (inj:K->A->K->A) i ((x:idx->K->A) e i) k`]
      GROUP_SUM_SUPERSET) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN ANTS_TAC THENL
     [EXPAND_TAC "inj" THEN ASM_SIMP_TAC[RESTRICTION] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GROUP_SUM_SING] THEN EXPAND_TAC "inj" THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ARB:A` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`product_group J (G:K->A group)`; `J:K->bool`;
                   `\i. (inj:K->A->K->A) i ((x:idx->K->A) e i)`] GROUP_SUM) THEN
    ASM_SIMP_TAC[PRODUCT_GROUP; cartesian_product; IN_ELIM_THM; EXTENSIONAL];
    FIRST_X_ASSUM(MP_TAC o SPEC `e:idx`) THEN
    ASM_REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let RH_VIEW_KNOWS_RING_MUL_HOM = prove
 (`!(r:A ring) a.
        a IN ring_carrier r
        ==> group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (ring_mul r a) /\
            group_homomorphism (ring_additive_group r,ring_additive_group r)
                               (\b. ring_mul r b a)`,
  SIMP_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
           RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB]);;

let RH_VIEW_KNOWS_MUL = prove
 (`!(V:(real^2)view) q (r:A ring) x y (f:real^2->real) g h.
        FINITE (ring_carrier r) /\
        rh_view_knows V q (ring_additive_group r) x f /\
        rh_view_knows V q (ring_additive_group r) y g /\
        (!P Q. h (P + Q) <= f P + g Q)
        ==> rh_view_knows V q (ring_additive_group r)
                          (\e. ring_mul r (x e) (y e)) h`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_BILINEAR THEN ASM_SMT_TAC[RING_ADDITIVE_GROUP;
    ABELIAN_RING_ADDITIVE_GROUP; RH_VIEW_KNOWS_RING_MUL_HOM]);;

let RH_VIEW_KNOWS_CONST_MUL = prove
 (`!(V:(real^2)view) q (r:A ring) x (f:real^2->real) a.
        FINITE (ring_carrier r) /\ a IN ring_carrier r /\
        rh_view_knows V q (ring_additive_group r) x f
        ==> rh_view_knows V q (ring_additive_group r)
                          (\e. ring_mul r a (x e)) f`,
  ASM_SMT_TAC[RH_VIEW_KNOWS_MAP; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
    RH_VIEW_KNOWS_RING_MUL_HOM]);;

(* ------------------------------------------------------------------------- *)
(* Change of context.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_KNOWS_COMAP_LE_CARRIER = prove
 (`!(V:(real^2)view) W t e.
        rh_view_le (rh_view_comap (rh_view_carrier W) V t) (rh_view_center W) /\
        e IN rh_view_carrier W
        ==> t e IN rh_view_carrier V`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_view_comap (rh_view_carrier (W:(real^2)view)) (V:(real^2)view) t`;
                 `rh_view_center (W:(real^2)view)`; `e:idx`]
    RH_VIEW_HOLDS_LE_CARRIER) THEN
  ASM_SIMP_TAC[RH_VIEW_REL_CENTER; RH_VIEW_REL_COMAP; IN_ELIM_THM]);;

let RH_VIEW_KNOWS_COMAP_OF_LE_LEMMA = prove
 (`!(V:(real^2)view) q (G:A group) x (f:real^2->real).
        rh_view_knows V q G x f
        ==> !W t. rh_view_le (rh_view_comap (rh_view_carrier W) V t)
                             (rh_view_center W)
                  ==> rh_view_knows W q G (\e. x (t e)) f`,
  MATCH_MP_TAC RH_VIEW_KNOWS_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THENL
   [(* zero *)
    ASM_SIMP_TAC[RH_VIEW_KNOWS_RULES; RH_VIEW_KNOWS_COMAP_LE_CARRIER];
    (* of_holds *)
    MATCH_MP_TAC(el 1 (CONJUNCTS RH_VIEW_KNOWS_RULES)) THEN
    ASM_SMT_TAC[RH_VIEW_KNOWS_COMAP_LE_CARRIER; RH_VIEW_HOLDS_PULL_CENTER];
    (* weaken *)
    ASM_SMT_TAC[RH_VIEW_KNOWS_RULES];
    (* add *)
    MATCH_MP_TAC(el 3 (CONJUNCTS RH_VIEW_KNOWS_RULES)) THEN ASM_SIMP_TAC[];
    (* neg *)
    MATCH_MP_TAC(el 4 (CONJUNCTS RH_VIEW_KNOWS_RULES)) THEN ASM_SIMP_TAC[];
    (* map *)
    MATCH_MP_TAC(el 5 (CONJUNCTS RH_VIEW_KNOWS_RULES)) THEN
    EXISTS_TAC `G:A group` THEN ASM_SIMP_TAC[];
    (* bilinear *)
    MP_TAC(ISPECL [`W:(real^2)view`; `q:num`; `G:A group`; `H:A group`;
                   `M:A group`; `\e. (x:idx->A) ((t:idx->idx) e)`;
                   `\e. (y:idx->A) ((t:idx->idx) e)`; `u:A->A->A`;
                   `f:real^2->real`; `g:real^2->real`; `h:real^2->real`]
      (el 6 (CONJUNCTS RH_VIEW_KNOWS_RULES))) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    (* sup *)
    ASM_SIMP_TAC[RH_VIEW_KNOWS_RULES];
    (* congr *)
    ASM_SMT_TAC[RH_VIEW_KNOWS_RULES; RH_VIEW_KNOWS_COMAP_LE_CARRIER]]);;

let RH_VIEW_KNOWS_COMAP_OF_LE = prove
 (`!(V:(real^2)view) (W:(real^2)view) q (G:A group) x (f:real^2->real) t.
        rh_view_knows V q G x f /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V t) (rh_view_center W)
        ==> rh_view_knows W q G (\e. x (t e)) f`,
  MESON_TAC[RH_VIEW_KNOWS_COMAP_OF_LE_LEMMA]);;

let RH_VIEW_KNOWS_MONO_CENTER = prove
 (`!(V:(real^2)view) (W:(real^2)view) q (G:A group) x (f:real^2->real).
        rh_view_knows V q G x f /\ rh_view_le V (rh_view_center W)
        ==> rh_view_knows W q G x f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:(real^2)view`; `W:(real^2)view`; `q:num`; `G:A group`;
                 `x:idx->A`; `f:real^2->real`; `\e:idx. e`]
    RH_VIEW_KNOWS_COMAP_OF_LE) THEN
  ASM_SMT_TAC[ETA_AX; rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER; RH_VIEW_REL_IN]);;

let RH_VIEW_KNOWS_MONO = prove
 (`!(V:(real^2)view) (W:(real^2)view) q (G:A group) x (f:real^2->real).
        rh_view_knows V q G x f /\ rh_view_le V W
        ==> rh_view_knows W q G x f`,
  ASM_SMT_TAC[RH_VIEW_KNOWS_MONO_CENTER; rh_view_le; RH_VIEW_REL_CENTER]);;

(* ------------------------------------------------------------------------- *)
(* Recovering a summand where the other summands are known.                  *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_KNOWS_RECOVER = prove
 (`!(V:(real^2)view) q (G:A group) (n:num) (J:K->bool) (x:K->idx->A)
    (f:K->real^2->real) g h i.
        G isomorphic_group integer_mod_group (q EXP n) /\
        FINITE J /\ i IN J /\
        rh_view_knows V q G (\e. group_sum G J (\j. x j e)) g /\
        (!j. j IN J ==> rh_view_knows V q G (x j) (f j)) /\
        (!P. h P <= f i P \/
             (h P <= g P /\ !j. j IN J /\ ~(j = i) ==> h P <= f j P))
        ==> rh_view_knows V q G (x i) h`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `m = \P:real^2.
     if (h:real^2->real) P <= (g:real^2->real) P /\
        (!j:K. j IN J /\ ~(j = i) ==> h P <= (f:K->real^2->real) j P)
     then h P else &0` THEN
  SUBGOAL_THEN
   `rh_view_knows V q (G:A group)
      (\e. group_sum G J (\j. (x:K->idx->A) j e)) m /\
    (!j. j IN J DELETE i ==> rh_view_knows V q G (x j) m)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN_HOMOGENEOUS THENL
     [EXISTS_TAC `g:real^2->real`; EXISTS_TAC `(f:K->real^2->real) j`] THEN
    ASM_SMT_TAC[VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_view_knows V q (G:A group) ((x:K->idx->A) i) m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
    EXISTS_TAC `\e. group_div (G:A group)
                      (group_sum G J (\j. (x:K->idx->A) j e))
                      (group_sum G (J DELETE i) (\j. x j e))` THEN
    ASM_SIMP_TAC[RH_VIEW_KNOWS_SUB; RH_VIEW_KNOWS_SUM; FINITE_DELETE;
      RH_VIEW_KNOWS_IN_CARRIER] THEN
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `J = (i:K) INSERT (J DELETE i)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_DELETE; IN_DELETE;
      RH_VIEW_KNOWS_IN_CARRIER; DELETE_INSERT] THEN
    SUBGOAL_THEN `(J:K->bool) DELETE i DELETE i = J DELETE i` SUBST1_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[group_div; GROUP_MUL_ASSOC; GROUP_SUM; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID;
      RH_VIEW_KNOWS_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN THEN
  EXISTS_TAC `\P. max ((f:K->real^2->real) i P) ((m:real^2->real) P)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RH_VIEW_KNOWS_SUP; ETA_AX];
    ASM_SMT_TAC[]]);;
