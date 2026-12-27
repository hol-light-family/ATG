(* ========================================================================= *)
(* Systems of site-local views (the equivalence relation of having the same  *)
(* local data at each site), their order and lattice operations, signals     *)
(* (copy, copies, atom, center), relabelling (comap), site maps (map),       *)
(* products (prod, pi, pow), pure factors, and the view of a layout.         *)
(*                                                                           *)
(* Representation. A view has a carrier D, a set of idx (possibly infinite;  *)
(* infinite data such as finitely supported functions are to be coded in     *)
(* idx), and a relation between the elements of D at each site. It is an     *)
(* element of the type (S)view, whose elements are the pairs (D,R) with R s  *)
(* an equivalence on D at each site, R normalized to D, and finite support   *)
(* (rh_view_valid). Accessors: rh_view_carrier V and rh_view_rel V. As for   *)
(* layouts, views are equal iff their relations are (RH_VIEW_EXT), and       *)
(* x IN rh_view_carrier V <=> rh_view_rel V s x x for any site s             *)
(* (RH_VIEW_IN_CARRIER).                                                     *)
(*                                                                           *)
(* Operations: rh_view_bot D (the bottom view on D), rh_view_sup V W (the    *)
(* supremum, on the intersection of the carriers), rh_view_le V W (the       *)
(* order: W has more information), rh_view_join D J V (the join over a       *)
(* finite index set J; the carrier D is explicit, intersected with the       *)
(* carriers of the V i), rh_view_copy D s f, rh_view_copies D s f,           *)
(* rh_view_atom s D, rh_view_center V (for sites real^N, the origin vec 0),  *)
(* rh_view_comap Y V f (the carrier is the set of y in Y with f y in the     *)
(* carrier of V), rh_view_map, rh_view_prod (on ixprod), rh_view_pi J V (on  *)
(* ixpi), rh_view_pow V n, rh_view_has, rh_view_separates,                   *)
(* rh_view_pure k V TT (coefficients in a ring k), and                       *)
(* tr_tensor_layout_view L (the view of the layout L, carrier the format of  *)
(* L).                                                                       *)
(*                                                                           *)
(* The lemmas RH_VIEW_REL_... give the carrier and the relation of each      *)
(* operation, with the carrier membership; the order and the lattice         *)
(* operations are the constants rh_view_le, rh_view_bot, rh_view_sup with    *)
(* their lemmas; rh_view_pure is as for layouts (the local factors are       *)
(* quantified on the finite site set, with carrier conditions).              *)
(* Arithmetic priority: num (prioritize_num).                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_layout_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of views.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_view_valid = new_definition
 `rh_view_valid (D:idx->bool) (R:S->idx->idx->bool) <=>
    (!s x y. R s x y ==> x IN D /\ y IN D) /\
    (!s x. x IN D ==> R s x x) /\
    (!s x y. R s x y ==> R s y x) /\
    (!s x y z. R s x y /\ R s y z ==> R s x z) /\
    FINITE {s | ?x y. x IN D /\ y IN D /\ ~R s x y}`;;

let RH_VIEW_EXISTS = prove
 (`?p:(idx->bool)#(S->idx->idx->bool). rh_view_valid (FST p) (SND p)`,
  EXISTS_TAC `({}:idx->bool),(\(s:S) (x:idx) (y:idx). F)` THEN
  REWRITE_TAC[rh_view_valid; NOT_IN_EMPTY; EMPTY_GSPEC; FINITE_EMPTY]);;

let RH_VIEW_TYBIJ = new_type_definition "view"
  ("rh_view_abs","rh_view_rep") RH_VIEW_EXISTS;;

let rh_view_carrier = new_definition
 `rh_view_carrier (V:(S)view) = FST(rh_view_rep V)`;;

let rh_view_rel = new_definition
 `rh_view_rel (V:(S)view) = SND(rh_view_rep V)`;;

let RH_VIEW_VALID = prove
 (`!V:(S)view. rh_view_valid (rh_view_carrier V) (rh_view_rel V)`,
  ASM_SMT_TAC[rh_view_carrier; rh_view_rel; RH_VIEW_TYBIJ]);;

let RH_VIEW_REL_IN = prove
 (`!(V:(S)view) s x y.
     rh_view_rel V s x y ==> x IN rh_view_carrier V /\ y IN rh_view_carrier V`,
  SMT_TAC[RH_VIEW_VALID; rh_view_valid]);;

let RH_VIEW_REFL = prove
 (`!(V:(S)view) s x. x IN rh_view_carrier V ==> rh_view_rel V s x x`,
  SMT_TAC[RH_VIEW_VALID; rh_view_valid]);;

let RH_VIEW_SYMM = prove
 (`!(V:(S)view) s x y. rh_view_rel V s x y ==> rh_view_rel V s y x`,
  SMT_TAC[RH_VIEW_VALID; rh_view_valid]);;

let RH_VIEW_TRANS = prove
 (`!(V:(S)view) s x y z.
     rh_view_rel V s x y /\ rh_view_rel V s y z ==> rh_view_rel V s x z`,
  SMT_TAC[RH_VIEW_VALID; rh_view_valid]);;

let RH_VIEW_IN_CARRIER = prove
 (`!(V:(S)view) s x. x IN rh_view_carrier V <=> rh_view_rel V s x x`,
  MESON_TAC[RH_VIEW_REFL; RH_VIEW_REL_IN]);;

let RH_VIEW_EXT = prove
 (`!V W:(S)view.
     V = W <=> !s x y. rh_view_rel V s x y <=> rh_view_rel W s x y`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `rh_view_carrier (V:(S)view) = rh_view_carrier (W:(S)view)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION] THEN ASM_MESON_TAC[RH_VIEW_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_view_rel (V:(S)view) = rh_view_rel (W:(S)view)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_VIEW_TYBIJ; rh_view_carrier; rh_view_rel]);;

let rh_view_mk = new_definition
 `rh_view_mk (D:idx->bool) (R:S->idx->idx->bool) =
    rh_view_abs (D,(\s x y. x IN D /\ y IN D /\ R s x y))`;;

let RH_VIEW_MK = prove
 (`!D (R:S->idx->idx->bool).
      (!s x. x IN D ==> R s x x) /\
      (!s x y. x IN D /\ y IN D /\ R s x y ==> R s y x) /\
      (!s x y z. x IN D /\ y IN D /\ z IN D /\ R s x y /\ R s y z
                 ==> R s x z) /\
      FINITE {s | ?x y. x IN D /\ y IN D /\ ~R s x y}
      ==> rh_view_carrier (rh_view_mk D R) = D /\
          (!s x y. rh_view_rel (rh_view_mk D R) s x y <=>
                   x IN D /\ y IN D /\ R s x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_view_carrier; rh_view_rel; rh_view_mk] THEN
  SUBGOAL_THEN
   `rh_view_rep(rh_view_abs
      (D,(\s x y. x IN D /\ y IN D /\ (R:S->idx->idx->bool) s x y))) =
    (D,(\s x y. x IN D /\ y IN D /\ R s x y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 RH_VIEW_TYBIJ); rh_view_valid] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Support, availability, separation, order.                                 *)
(* ------------------------------------------------------------------------- *)

let rh_view_supp = new_definition
 `rh_view_supp (V:(S)view) =
    {s | ?x y. x IN rh_view_carrier V /\ y IN rh_view_carrier V /\
               ~rh_view_rel V s x y}`;;

let RH_VIEW_FINITE_SUPP = prove
 (`!V:(S)view. FINITE (rh_view_supp V)`,
  ASM_SMT_TAC[rh_view_supp; RH_VIEW_VALID; rh_view_valid]);;

let RH_VIEW_REL_OF_NOT_MEM = prove
 (`!(V:(S)view) s x y.
     ~(s IN rh_view_supp V) /\
     x IN rh_view_carrier V /\ y IN rh_view_carrier V
     ==> rh_view_rel V s x y`,
  REWRITE_TAC[rh_view_supp; IN_ELIM_THM] THEN MESON_TAC[]);;

let rh_view_has = new_definition
 `rh_view_has (V:(S)view) s (f:idx->A) <=>
    !x y. rh_view_rel V s x y ==> f x = f y`;;

let rh_view_separates = new_definition
 `rh_view_separates (V:(S)view) <=>
    !x y. (!s. rh_view_rel V s x y) ==> x = y`;;

let rh_view_le = new_definition
 `rh_view_le (V:(S)view) (W:(S)view) <=>
    !s x y. rh_view_rel W s x y ==> rh_view_rel V s x y`;;

let RH_VIEW_LE_DEF = prove
 (`!V W:(S)view.
     rh_view_le V W <=> !s x y. rh_view_rel W s x y ==> rh_view_rel V s x y`,
  REWRITE_TAC[rh_view_le]);;

let RH_VIEW_LE_REFL = prove
 (`!V:(S)view. rh_view_le V V`,
  REWRITE_TAC[rh_view_le]);;

let RH_VIEW_LE_TRANS = prove
 (`!U V W:(S)view. rh_view_le U V /\ rh_view_le V W ==> rh_view_le U W`,
  REWRITE_TAC[rh_view_le] THEN MESON_TAC[]);;

let RH_VIEW_LE_ANTISYM = prove
 (`!V W:(S)view. rh_view_le V W /\ rh_view_le W V <=> V = W`,
  REWRITE_TAC[rh_view_le; RH_VIEW_EXT] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Bottom, supremum, finite joins.                                           *)
(* ------------------------------------------------------------------------- *)

let rh_view_bot = new_definition
 `(rh_view_bot:(idx->bool)->(S)view) D = rh_view_mk D (\s x y. T)`;;

let RH_VIEW_REL_BOT = prove
 (`!D. rh_view_carrier (rh_view_bot D:(S)view) = D /\
       !s x y. rh_view_rel (rh_view_bot D:(S)view) s x y <=> x IN D /\ y IN D`,
  ASM_SIMP_TAC[rh_view_bot; RH_VIEW_MK; EMPTY_GSPEC; FINITE_EMPTY]);;

let RH_VIEW_BOT_LE = prove
 (`!D (V:(S)view). rh_view_carrier V SUBSET D ==> rh_view_le (rh_view_bot D) V`,
  ASM_SIMP_TAC[rh_view_le; RH_VIEW_REL_BOT; SUBSET; RH_VIEW_REL_IN]);;

let rh_view_sup = new_definition
 `rh_view_sup (V:(S)view) (W:(S)view) =
    rh_view_mk (rh_view_carrier V INTER rh_view_carrier W)
      (\s x y. rh_view_rel V s x y /\ rh_view_rel W s x y)`;;

let RH_VIEW_REL_SUP = prove
 (`!V W:(S)view.
     rh_view_carrier (rh_view_sup V W) =
       rh_view_carrier V INTER rh_view_carrier W /\
     !s x y. rh_view_rel (rh_view_sup V W) s x y <=>
             rh_view_rel V s x y /\ rh_view_rel W s x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_sup] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_VIEW_MK o lhand o snd) THEN
  REWRITE_TAC[IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[RH_VIEW_REFL];
      MESON_TAC[RH_VIEW_SYMM];
      MESON_TAC[RH_VIEW_TRANS];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `rh_view_supp (V:(S)view) UNION rh_view_supp (W:(S)view)` THEN
      REWRITE_TAC[FINITE_UNION; RH_VIEW_FINITE_SUPP; SUBSET; IN_ELIM_THM; IN_UNION;
        rh_view_supp] THEN
      MESON_TAC[]];
    ASM_SMT_TAC[RH_VIEW_REL_IN]]);;

let RH_VIEW_LE_SUP = prove
 (`(!V W:(S)view. rh_view_le V (rh_view_sup V W)) /\
   (!V W:(S)view. rh_view_le W (rh_view_sup V W)) /\
   (!U V W:(S)view.
      rh_view_le V U /\ rh_view_le W U ==> rh_view_le (rh_view_sup V W) U)`,
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_SUP] THEN MESON_TAC[]);;

let rh_view_join = new_definition
 `rh_view_join (D:idx->bool) (J:B->bool) (V:B->(S)view) =
    rh_view_mk {x | x IN D /\ !i. i IN J ==> x IN rh_view_carrier (V i)}
      (\s x y. !i. i IN J ==> rh_view_rel (V i) s x y)`;;

let RH_VIEW_REL_JOIN = prove
 (`!D (J:B->bool) (V:B->(S)view).
     FINITE J
     ==> rh_view_carrier (rh_view_join D J V) =
           {x | x IN D /\ !i. i IN J ==> x IN rh_view_carrier (V i)} /\
         !s x y. rh_view_rel (rh_view_join D J V) s x y <=>
                 x IN D /\ y IN D /\ !i. i IN J ==> rh_view_rel (V i) s x y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_view_join] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_VIEW_MK o lhand o snd) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[RH_VIEW_REFL];
      MESON_TAC[RH_VIEW_SYMM];
      MESON_TAC[RH_VIEW_TRANS];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `UNIONS {rh_view_supp ((V:B->(S)view) i) | i IN J}` THEN
      ASM_SIMP_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FINITE_IMAGE; FORALL_IN_IMAGE;
                   RH_VIEW_FINITE_SUPP] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE;
                  rh_view_supp] THEN
      MESON_TAC[]];
    ASM_SMT_TAC[RH_VIEW_REL_IN]]);;

(* ------------------------------------------------------------------------- *)
(* Signals.                                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_view_copy = new_definition
 `rh_view_copy (D:idx->bool) (s:S) (f:idx->A) =
    rh_view_mk D (\t x y. t = s ==> f x = f y)`;;

let RH_VIEW_REL_COPY = prove
 (`!D (s:S) (f:idx->A).
     rh_view_carrier (rh_view_copy D s f) = D /\
     !t x y. rh_view_rel (rh_view_copy D s f) t x y <=>
             x IN D /\ y IN D /\ (t = s ==> f x = f y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_copy] THEN
  MATCH_MP_TAC RH_VIEW_MK THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[]; MESON_TAC[]; MESON_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{s:S}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]]);;

let rh_view_copies = new_definition
 `rh_view_copies (D:idx->bool) (s:S->bool) (f:idx->A) =
    rh_view_mk D (\t x y. t IN s ==> f x = f y)`;;

let RH_VIEW_REL_COPIES = prove
 (`!D (s:S->bool) (f:idx->A).
     FINITE s
     ==> rh_view_carrier (rh_view_copies D s f) = D /\
         !t x y. rh_view_rel (rh_view_copies D s f) t x y <=>
                 x IN D /\ y IN D /\ (t IN s ==> f x = f y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_view_copies] THEN
  ASM_SMT_TAC[RH_VIEW_MK; FINITE_SUBSET]);;

let rh_view_atom = new_definition
 `rh_view_atom (s:S) (D:idx->bool) = rh_view_copy D s (\x. x)`;;

let RH_VIEW_REL_ATOM = prove
 (`!(s:S) D.
     rh_view_carrier (rh_view_atom s D) = D /\
     !t x y. rh_view_rel (rh_view_atom s D) t x y <=>
             x IN D /\ y IN D /\ (t = s ==> x = y)`,
  REWRITE_TAC[rh_view_atom; RH_VIEW_REL_COPY]);;

let rh_view_center = new_definition
 `rh_view_center (V:(real^N)view) =
    rh_view_sup V (rh_view_atom (vec 0) (rh_view_carrier V))`;;

let RH_VIEW_REL_CENTER = prove
 (`!V:(real^N)view.
     rh_view_carrier (rh_view_center V) = rh_view_carrier V /\
     !s x y. rh_view_rel (rh_view_center V) s x y <=>
             rh_view_rel V s x y /\ (s = vec 0 ==> x = y)`,
  ASM_SMT_TAC[rh_view_center; RH_VIEW_REL_SUP; RH_VIEW_REL_ATOM; RH_VIEW_REL_IN]);;

(* ------------------------------------------------------------------------- *)
(* Relabelling, site maps, products.                                         *)
(* ------------------------------------------------------------------------- *)

let rh_view_comap = new_definition
 `rh_view_comap (Y:idx->bool) (V:(S)view) (f:idx->idx) =
    rh_view_mk {y | y IN Y /\ f y IN rh_view_carrier V}
      (\s x y. rh_view_rel V s (f x) (f y))`;;

let RH_VIEW_REL_COMAP = prove
 (`!Y (V:(S)view) f.
     rh_view_carrier (rh_view_comap Y V f) =
       {y | y IN Y /\ f y IN rh_view_carrier V} /\
     !s x y. rh_view_rel (rh_view_comap Y V f) s x y <=>
             x IN Y /\ y IN Y /\ rh_view_rel V s (f x) (f y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_comap] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_VIEW_MK o lhand o snd) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[RH_VIEW_REFL];
      MESON_TAC[RH_VIEW_SYMM];
      MESON_TAC[RH_VIEW_TRANS];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `rh_view_supp (V:(S)view)` THEN
      REWRITE_TAC[RH_VIEW_FINITE_SUPP; SUBSET; IN_ELIM_THM; rh_view_supp] THEN
      MESON_TAC[]];
    ASM_SMT_TAC[RH_VIEW_REL_IN]]);;

let rh_view_map = new_definition
 `rh_view_map (V:(S)view) (f:S->S') =
    rh_view_mk (rh_view_carrier V)
      (\t x y. !s. f s = t ==> rh_view_rel V s x y)`;;

let RH_VIEW_REL_MAP = prove
 (`!(V:(S)view) (f:S->S').
     rh_view_carrier (rh_view_map V f) = rh_view_carrier V /\
     !t x y. rh_view_rel (rh_view_map V f) t x y <=>
             x IN rh_view_carrier V /\ y IN rh_view_carrier V /\
             !s. f s = t ==> rh_view_rel V s x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_map] THEN
  MATCH_MP_TAC RH_VIEW_MK THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[RH_VIEW_REFL];
    MESON_TAC[RH_VIEW_SYMM];
    MESON_TAC[RH_VIEW_TRANS];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (f:S->S') (rh_view_supp V)` THEN
    SIMP_TAC[FINITE_IMAGE; RH_VIEW_FINITE_SUPP; SUBSET; IN_ELIM_THM; IN_IMAGE;
      rh_view_supp] THEN
    MESON_TAC[]]);;

let rh_view_prod = new_definition
 `rh_view_prod (V:(S)view) (W:(S)view) =
    rh_view_sup
      (rh_view_comap (ixprod (rh_view_carrier V) (rh_view_carrier W)) V ixfst)
      (rh_view_comap (ixprod (rh_view_carrier V) (rh_view_carrier W)) W ixsnd)`;;

let RH_VIEW_REL_PROD = prove
 (`!V W:(S)view.
     rh_view_carrier (rh_view_prod V W) =
       ixprod (rh_view_carrier V) (rh_view_carrier W) /\
     !s a b. rh_view_rel (rh_view_prod V W) s a b <=>
             a IN ixprod (rh_view_carrier V) (rh_view_carrier W) /\
             b IN ixprod (rh_view_carrier V) (rh_view_carrier W) /\
             rh_view_rel V s (ixfst a) (ixfst b) /\
             rh_view_rel W s (ixsnd a) (ixsnd b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_view_prod; RH_VIEW_REL_SUP; RH_VIEW_REL_COMAP] THEN
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]);;

let RH_VIEW_REL_PROD_PAIR = prove
 (`!V W:(S)view s x y x' y'.
     rh_view_rel (rh_view_prod V W) s (ixpair x y) (ixpair x' y') <=>
     rh_view_rel V s x x' /\ rh_view_rel W s y y'`,
  ASM_SMT_TAC[RH_VIEW_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR;
    RH_VIEW_REL_IN]);;

let rh_view_pi = new_definition
 `rh_view_pi (J:B->bool) (V:B->(S)view) =
    rh_view_join (ixpi J (\i. rh_view_carrier (V i))) J
      (\i. rh_view_comap (ixpi J (\i. rh_view_carrier (V i))) (V i)
             (\x. ixapp J x i))`;;

let RH_VIEW_REL_PI = prove
 (`!(J:B->bool) (V:B->(S)view).
     FINITE J
     ==> rh_view_carrier (rh_view_pi J V) = ixpi J (\i. rh_view_carrier (V i)) /\
         !s x y. rh_view_rel (rh_view_pi J V) s x y <=>
                 x IN ixpi J (\i. rh_view_carrier (V i)) /\
                 y IN ixpi J (\i. rh_view_carrier (V i)) /\
                 !i. i IN J ==> rh_view_rel (V i) s (ixapp J x i) (ixapp J y i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[rh_view_pi; RH_VIEW_REL_JOIN; RH_VIEW_REL_COMAP] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let rh_view_pow = new_definition
 `rh_view_pow (V:(S)view) n = rh_view_pi {i | i < n} (\i:num. V)`;;

let RH_VIEW_REL_POW = prove
 (`!(V:(S)view) n.
     rh_view_carrier (rh_view_pow V n) = ixpow (rh_view_carrier V) n /\
     !s x y. rh_view_rel (rh_view_pow V n) s x y <=>
             x IN ixpow (rh_view_carrier V) n /\
             y IN ixpow (rh_view_carrier V) n /\
             !i. i < n ==> rh_view_rel V s (ixapp {i | i < n} x i)
                                           (ixapp {i | i < n} y i)`,
  SIMP_TAC[rh_view_pow; ixpow; RH_VIEW_REL_PI; FINITE_NUMSEG_LT; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Pure factors; the view of a layout.                                       *)
(* ------------------------------------------------------------------------- *)

let rh_view_pure = new_definition
 `rh_view_pure (k:A ring) (V:(S)view) (TT:idx->A) <=>
    ?s c f. FINITE s /\ c IN ring_carrier k /\
            (!i x. i IN s /\ x IN rh_view_carrier V
                   ==> f i x IN ring_carrier k) /\
            (!i. i IN s ==> rh_view_has V i (f i)) /\
            (!x. x IN rh_view_carrier V
                 ==> TT x = ring_mul k c (ring_product k s (\i. f i x)))`;;

let tr_tensor_layout_view = new_definition
 `tr_tensor_layout_view (L:(S)layout) =
    rh_view_mk (tr_tensor_layout_fmt L) (tr_tensor_layout_rel L)`;;

let TR_TENSOR_LAYOUT_REL_VIEW = prove
 (`!L:(S)layout.
     rh_view_carrier (tr_tensor_layout_view L) = tr_tensor_layout_fmt L /\
     !s x y. rh_view_rel (tr_tensor_layout_view L) s x y <=>
             tr_tensor_layout_rel L s x y`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_view] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_VIEW_MK o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REFL; TR_TENSOR_LAYOUT_SYMM;
     TR_TENSOR_LAYOUT_TRANS; tr_tensor_layout_supp; TR_TENSOR_LAYOUT_FINITE_SUPP];
    SIMP_TAC[] THEN MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]]);;
