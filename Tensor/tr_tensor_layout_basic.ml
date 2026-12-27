(* ========================================================================= *)
(* Layout operations, locality and product decomposition.                    *)
(*                                                                           *)
(* Supports (TR_TENSOR_LAYOUT_SUPP_ATOM ... TR_TENSOR_LAYOUT_FINITE_SUPP),   *)
(* the functoriality of tr_tensor_layout_map (TR_TENSOR_LAYOUT_MAP_ID ...    *)
(* TR_TENSOR_LAYOUT_MAP_CONGR), local maps and site-local                    *)
(* functions (TR_TENSOR_LAYOUT_LOCAL_ID ...                                  *)
(* TR_TENSOR_LAYOUT_LOCAL_SYMM), and the decomposition of a layout into      *)
(* its legs (tr_tensor_layout_coord, tr_tensor_layout_leg,                   *)
(* tr_tensor_layout_leg_equiv_on).                                           *)
(*                                                                           *)
(* Notes on the statements:                                                  *)
(* - TR_TENSOR_LAYOUT_FINITE_SUPP needs no hypothesis (formats are finite by *)
(*   the layout type);                                                       *)
(* - local maps are functions idx -> idx; a local map sends the format into  *)
(*   the format (TR_TENSOR_LAYOUT_LOCAL_IN); TR_TENSOR_LAYOUT_LOCAL_CONST    *)
(*   needs its value in the target format; TR_TENSOR_LAYOUT_LOCAL_PI takes   *)
(*   the components g i of the map (the map is then                          *)
(*   x |-> ixfun J (\i. g i x)); bijections of formats are functions e with  *)
(*   BIJ e (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M), with an        *)
(*   explicit inverse where one is needed (TR_TENSOR_LAYOUT_LOCAL_SYMM);     *)
(* - the leg tr_tensor_layout_leg L s is the set of the canonical            *)
(*   representatives tr_tensor_layout_coord L s x =                          *)
(*   (@y. tr_tensor_layout_rel L s x y), a subset of the format: a           *)
(*   representative is its own coordinate (TR_TENSOR_LAYOUT_COORD_OUT), and  *)
(*   a function that is site-local at s takes the same value at x and at     *)
(*   the coordinate of x (TR_TENSOR_LAYOUT_AT_LIFT_COORD);                   *)
(* - tr_tensor_layout_leg_equiv_on L B decomposes over any finite B          *)
(*   containing the support, as codes                                        *)
(*   ixfun B (\s. tr_tensor_layout_coord L s x);                             *)
(*   TR_TENSOR_LAYOUT_LOCAL_LEG_EQUIV_ON is stated for the layout            *)
(*   tr_tensor_layout_pi B                                                   *)
(*     (\s. tr_tensor_layout_atom s (tr_tensor_layout_leg L s)).             *)
(* Arithmetic priority: num (prioritize_num).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 60 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_layout.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Shorthand rel lemmas for the derived layouts.                             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_REL_WIRE = prove
 (`!s t:S X.
     FINITE X
     ==> tr_tensor_layout_fmt (tr_tensor_layout_wire s t X) = ixprod X X /\
         !u x y x' y'.
           tr_tensor_layout_rel (tr_tensor_layout_wire s t X) u
             (ixpair x y) (ixpair x' y') <=>
           x IN X /\ y IN X /\ x' IN X /\ y' IN X /\
           (u = s ==> x = x') /\ (u = t ==> y = y')`,
  SIMP_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_REL_PROD;
           TR_TENSOR_LAYOUT_REL_PROD_PAIR; TR_TENSOR_LAYOUT_REL_ATOM] THEN
  SMT_TAC[]);;

let TR_TENSOR_LAYOUT_REL_SHARED = prove
 (`!J (f:B->S) X.
     FINITE J /\ FINITE X
     ==> tr_tensor_layout_fmt (tr_tensor_layout_shared J f X) =
           ixpi J (\i. X) /\
         !s x y. tr_tensor_layout_rel (tr_tensor_layout_shared J f X) s x y <=>
                 x IN ixpi J (\i. X) /\ y IN ixpi J (\i. X) /\
                 !i. i IN J /\ f i = s ==> ixapp J x i = ixapp J y i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_layout_shared;
    TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_ATOM] THEN
  ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

(* ------------------------------------------------------------------------- *)
(* Supports.                                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_SUPP_ATOM = prove
 (`!s:S X. FINITE X ==> tr_tensor_layout_supp (tr_tensor_layout_atom s X) SUBSET {s}`,
  SIMP_TAC[SUBSET; tr_tensor_layout_supp; IN_ELIM_THM; IN_SING;
           TR_TENSOR_LAYOUT_REL_ATOM] THEN
  MESON_TAC[]);;

let TR_TENSOR_LAYOUT_SUPP_PROD = prove
 (`!L M:(S)layout.
     tr_tensor_layout_supp (tr_tensor_layout_prod L M) SUBSET
     tr_tensor_layout_supp L UNION tr_tensor_layout_supp M`,
  REWRITE_TAC[SUBSET; IN_UNION; tr_tensor_layout_supp; IN_ELIM_THM;
              TR_TENSOR_LAYOUT_REL_PROD] THEN
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let TR_TENSOR_LAYOUT_SUPP_PI = prove
 (`!J (D:B->(S)layout).
     FINITE J
     ==> tr_tensor_layout_supp (tr_tensor_layout_pi J D) SUBSET
         UNIONS {tr_tensor_layout_supp (D i) | i IN J}`,
  REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; tr_tensor_layout_supp] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_LAYOUT_SUPP_POW = prove
 (`!(L:(S)layout) n.
     tr_tensor_layout_supp (tr_tensor_layout_pow L n) SUBSET
     tr_tensor_layout_supp L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_pow] THEN
  TRANS_TAC SUBSET_TRANS `UNIONS {tr_tensor_layout_supp ((\i:num. L:(S)layout) i) | i
    IN {i | i < n}}` THEN
  SIMP_TAC[TR_TENSOR_LAYOUT_SUPP_PI; FINITE_NUMSEG_LT; UNIONS_SUBSET; FORALL_IN_GSPEC;
    SUBSET_REFL]);;

let TR_TENSOR_LAYOUT_SUPP_COMAP = prove
 (`!Y (L:(S)layout) e.
     BIJ e Y (tr_tensor_layout_fmt L)
     ==> tr_tensor_layout_supp (tr_tensor_layout_comap Y L e) =
         tr_tensor_layout_supp L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[tr_tensor_layout_supp;
    MATCH_MP TR_TENSOR_LAYOUT_REL_COMAP th]) THEN
  ASM_SMT_TAC[BIJ; SURJ]);;

let TR_TENSOR_LAYOUT_SUPP_MAP = prove
 (`!(L:(S)layout) (f:S->S').
     tr_tensor_layout_supp (tr_tensor_layout_map L f) =
     IMAGE f (tr_tensor_layout_supp L)`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; tr_tensor_layout_supp; IN_ELIM_THM;
              TR_TENSOR_LAYOUT_REL_MAP] THEN
  MESON_TAC[]);;

let TR_TENSOR_LAYOUT_SUBSINGLETON_OF_SUPP = prove
 (`!L:(S)layout.
     tr_tensor_layout_supp L = {}
     ==> !x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
               ==> x = y`,
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; tr_tensor_layout_supp; IN_ELIM_THM] THEN
  MESON_TAC[TR_TENSOR_LAYOUT_SEPARATE]);;

let TR_TENSOR_LAYOUT_INJ_ON_REL = prove
 (`!(L:(S)layout) s t.
     s IN tr_tensor_layout_supp L /\ t IN tr_tensor_layout_supp L /\
     tr_tensor_layout_rel L s = tr_tensor_layout_rel L t
     ==> s = t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_supp; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x:idx` (X_CHOOSE_THEN `y:idx` STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "e"))) THEN
  ASM_CASES_TAC `t:S = s` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:(S)layout`; `\i:S. if i = s then x:idx else y`]
    TR_TENSOR_LAYOUT_GLUE) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SYMM; TR_TENSOR_LAYOUT_TRANS]);;

let TR_TENSOR_LAYOUT_FINITE_SUPP = prove
 (`!L:(S)layout. FINITE (tr_tensor_layout_supp L)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\s:S. {p | p IN tr_tensor_layout_fmt (L:(S)layout) CROSS
                      tr_tensor_layout_fmt L /\
                 tr_tensor_layout_rel L s (FST p) (SND p)}`;
    `tr_tensor_layout_supp (L:(S)layout)`] FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:S`; `t:S`] THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_INJ_ON_REL THEN EXISTS_TAC `L:(S)layout` THEN
    ASM_REWRITE_TAC[FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `y:idx`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(x:idx,y:idx)` o REWRITE_RULE[EXTENSION]) THEN
    ASM_SMT_TAC[IN_CROSS; TR_TENSOR_LAYOUT_REL_IN];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{r | r SUBSET (tr_tensor_layout_fmt (L:(S)layout) CROSS
                               tr_tensor_layout_fmt L)}` THEN
    SIMP_TAC[FINITE_POWERSET; FINITE_CROSS; TR_TENSOR_LAYOUT_FINITE; SUBSET;
      FORALL_IN_IMAGE; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Map identities.                                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_MAP_ID = prove
 (`!L:(S)layout.
     tr_tensor_layout_map L (\s. s) = L /\ tr_tensor_layout_map L I = L`,
  REWRITE_TAC[TR_TENSOR_LAYOUT_EXT; TR_TENSOR_LAYOUT_REL_MAP; I_THM] THEN
  MESON_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let TR_TENSOR_LAYOUT_MAP_COMP = prove
 (`!(L:(S)layout) (f:S->S') (g:S'->S'').
     tr_tensor_layout_map L (\s. g (f s)) =
     tr_tensor_layout_map (tr_tensor_layout_map L f) g /\
     tr_tensor_layout_map L (g o f) =
     tr_tensor_layout_map (tr_tensor_layout_map L f) g`,
  REWRITE_TAC[TR_TENSOR_LAYOUT_EXT; TR_TENSOR_LAYOUT_REL_MAP; o_THM] THEN
  MESON_TAC[]);;

let TR_TENSOR_LAYOUT_MAP_ATOM = prove
 (`!(s:S) X (f:S->S').
     FINITE X
     ==> tr_tensor_layout_map (tr_tensor_layout_atom s X) f =
         tr_tensor_layout_atom (f s) X`,
  SIMP_TAC[TR_TENSOR_LAYOUT_EXT; TR_TENSOR_LAYOUT_REL_MAP;
           TR_TENSOR_LAYOUT_REL_ATOM] THEN
  MESON_TAC[]);;

let TR_TENSOR_LAYOUT_MAP_PROD = prove
 (`!L M:(S)layout (f:S->S').
     tr_tensor_layout_map (tr_tensor_layout_prod L M) f =
     tr_tensor_layout_prod (tr_tensor_layout_map L f) (tr_tensor_layout_map M f)`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_EXT; TR_TENSOR_LAYOUT_REL_MAP;
    TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_FST_SND]);;

let TR_TENSOR_LAYOUT_MAP_PI = prove
 (`!J (D:B->(S)layout) (f:S->S').
     FINITE J
     ==> tr_tensor_layout_map (tr_tensor_layout_pi J D) f =
         tr_tensor_layout_pi J (\i. tr_tensor_layout_map (D i) f)`,
  SIMP_TAC[TR_TENSOR_LAYOUT_EXT; TR_TENSOR_LAYOUT_REL_MAP;
           TR_TENSOR_LAYOUT_REL_PI] THEN
  SMT_TAC[TR_BASIC_IXAPP_IN_IXPI]);;

let TR_TENSOR_LAYOUT_MAP_POW = prove
 (`!(L:(S)layout) n (f:S->S').
     tr_tensor_layout_map (tr_tensor_layout_pow L n) f =
     tr_tensor_layout_pow (tr_tensor_layout_map L f) n`,
  SIMP_TAC[tr_tensor_layout_pow; TR_TENSOR_LAYOUT_MAP_PI; FINITE_NUMSEG_LT]);;

let TR_TENSOR_LAYOUT_MAP_COMAP = prove
 (`!Y (L:(S)layout) e (f:S->S').
     BIJ e Y (tr_tensor_layout_fmt L)
     ==> tr_tensor_layout_map (tr_tensor_layout_comap Y L e) f =
         tr_tensor_layout_comap Y (tr_tensor_layout_map L f) e`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_EXT;
    TR_TENSOR_LAYOUT_REL_COMAP; BIJ; SURJ]);;

let TR_TENSOR_LAYOUT_MAP_CONGR = prove
 (`!(L:(S)layout) (f:S->S') g.
     (!s. s IN tr_tensor_layout_supp L ==> f s = g s)
     ==> tr_tensor_layout_map L f = tr_tensor_layout_map L g`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_EXT; TR_TENSOR_LAYOUT_REL_MAP;
    TR_TENSOR_LAYOUT_REL_OF_NOT_MEM]);;

(* ------------------------------------------------------------------------- *)
(* Local maps and site-local functions.                                      *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_LOCAL_ID = prove
 (`!L:(S)layout. tr_tensor_layout_local L L (\x. x) /\
                 tr_tensor_layout_local L L I`,
  REWRITE_TAC[tr_tensor_layout_local; I_THM]);;

let TR_TENSOR_LAYOUT_LOCAL_CONST = prove
 (`!L M:(S)layout y.
     y IN tr_tensor_layout_fmt M ==> tr_tensor_layout_local L M (\x. y)`,
  SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REFL]);;

let TR_TENSOR_LAYOUT_LOCAL_FST = prove
 (`!L M:(S)layout. tr_tensor_layout_local (tr_tensor_layout_prod L M) L ixfst`,
  SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD]);;

let TR_TENSOR_LAYOUT_LOCAL_SND = prove
 (`!L M:(S)layout. tr_tensor_layout_local (tr_tensor_layout_prod L M) M ixsnd`,
  SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD]);;

let TR_TENSOR_LAYOUT_LOCAL_EVAL = prove
 (`!J (D:B->(S)layout) i.
     FINITE J /\ i IN J
     ==> tr_tensor_layout_local (tr_tensor_layout_pi J D) (D i)
           (\x. ixapp J x i)`,
  SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI]);;

let TR_TENSOR_LAYOUT_LOCAL_COMAP = prove
 (`!Y (L:(S)layout) e.
     BIJ e Y (tr_tensor_layout_fmt L)
     ==> tr_tensor_layout_local (tr_tensor_layout_comap Y L e) L e`,
  SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_COMAP]);;

let TR_TENSOR_LAYOUT_LOCAL_ATOM_IFF = prove
 (`!(L:(S)layout) s Y f.
     FINITE Y /\ (!x. x IN tr_tensor_layout_fmt L ==> f x IN Y)
     ==> (tr_tensor_layout_local L (tr_tensor_layout_atom s Y) f <=>
          tr_tensor_layout_at L s f)`,
  ASM_SMT_TAC[tr_tensor_layout_local; tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_TENSOR_LAYOUT_REL_IN]);;

let TR_TENSOR_LAYOUT_AT_ATOM = prove
 (`!(s:S) X (f:idx->A).
     FINITE X ==> tr_tensor_layout_at (tr_tensor_layout_atom s X) s f`,
  SIMP_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_ATOM]);;

let TR_TENSOR_LAYOUT_AT_LOCAL_ATOM = prove
 (`!(L:(S)layout) s Y f.
     FINITE Y /\ (!x. x IN tr_tensor_layout_fmt L ==> f x IN Y) /\
     tr_tensor_layout_at L s f
     ==> tr_tensor_layout_local L (tr_tensor_layout_atom s Y) f`,
  MESON_TAC[TR_TENSOR_LAYOUT_LOCAL_ATOM_IFF]);;

let TR_TENSOR_LAYOUT_LOCAL_COMP = prove
 (`!L M N:(S)layout f g.
     tr_tensor_layout_local M N g /\ tr_tensor_layout_local L M f
     ==> tr_tensor_layout_local L N (\x. g (f x))`,
  REWRITE_TAC[tr_tensor_layout_local] THEN MESON_TAC[]);;

let TR_TENSOR_LAYOUT_AT_PULL = prove
 (`!L M:(S)layout s (g:idx->A) f.
     tr_tensor_layout_at M s g /\ tr_tensor_layout_local L M f
     ==> tr_tensor_layout_at L s (\x. g (f x))`,
  REWRITE_TAC[tr_tensor_layout_local; tr_tensor_layout_at] THEN MESON_TAC[]);;

let TR_TENSOR_LAYOUT_AT_THEN_APPLY = prove
 (`!(L:(S)layout) s (f:idx->A) (g:A->B).
     tr_tensor_layout_at L s f ==> tr_tensor_layout_at L s (\x. g (f x))`,
  REWRITE_TAC[tr_tensor_layout_at] THEN MESON_TAC[]);;

let TR_TENSOR_LAYOUT_LOCAL_PROD = prove
 (`!L M N:(S)layout f g.
     tr_tensor_layout_local L M f /\ tr_tensor_layout_local L N g
     ==> tr_tensor_layout_local L (tr_tensor_layout_prod M N)
           (\x. ixpair (f x) (g x))`,
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD_PAIR]);;

let TR_TENSOR_LAYOUT_LOCAL_PI = prove
 (`!(L:(S)layout) J (D:B->(S)layout) g.
     FINITE J /\ (!i. i IN J ==> tr_tensor_layout_local L (D i) (g i))
     ==> tr_tensor_layout_local L (tr_tensor_layout_pi J D)
           (\x. ixfun J (\i. g i x))`,
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI_FUN]);;

(* A tactic for locality of rearrangements of nested products (maps built   *)
(* from ixpair, ixfst, ixsnd): it unfolds locality and the product          *)
(* relations and calls MESON.                                                *)

let TR_TENSOR_LAYOUT_LOCAL_TAC =
  REWRITE_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
              TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  MESON_TAC[TR_TENSOR_LAYOUT_REL_IN; TR_BASIC_IXPROD_FST_SND];;

let TR_TENSOR_LAYOUT_LOCAL_MAP = prove
 (`!L M:(S)layout f (g:S->S').
     tr_tensor_layout_local L M f
     ==> tr_tensor_layout_local (tr_tensor_layout_map L g)
           (tr_tensor_layout_map M g) f`,
  ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_MAP;
    TR_TENSOR_LAYOUT_LOCAL_IN]);;

let TR_TENSOR_LAYOUT_AT_MAP = prove
 (`!(L:(S)layout) s (f:idx->A) (g:S->S').
     tr_tensor_layout_at L s f
     ==> tr_tensor_layout_at (tr_tensor_layout_map L g) (g s) f`,
  REWRITE_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_MAP] THEN
  MESON_TAC[]);;

let TR_TENSOR_LAYOUT_LOCAL_REL_IFF = prove
 (`!L M:(S)layout f.
     tr_tensor_layout_local L M f /\
     (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
            f x = f y ==> x = y)
     ==> !s x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
                 ==> (tr_tensor_layout_rel M s (f x) (f y) <=>
                      tr_tensor_layout_rel L s x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EQ_TAC THENL [DISCH_TAC; ASM_SMT_TAC[tr_tensor_layout_local]] THEN
  MP_TAC(ISPECL [`L:(S)layout`; `\i:S. if i = s then x:idx else y`]
    TR_TENSOR_LAYOUT_GLUE) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_SEPARATE; TR_TENSOR_LAYOUT_LOCAL_IN;
    tr_tensor_layout_local; TR_TENSOR_LAYOUT_TRANS; TR_TENSOR_LAYOUT_SYMM]);;

let TR_TENSOR_LAYOUT_LOCAL_SYMM = prove
 (`!L M:(S)layout e e'.
     tr_tensor_layout_local L M e /\
     BIJ e (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M) /\
     (!y. y IN tr_tensor_layout_fmt M
          ==> e' y IN tr_tensor_layout_fmt L /\ e (e' y) = y)
     ==> tr_tensor_layout_local M L e'`,
  ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_IN;
    TR_TENSOR_LAYOUT_LOCAL_REL_IFF; BIJ; INJ]);;

(* ------------------------------------------------------------------------- *)
(* Decomposition into legs.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_layout_coord = new_definition
 `tr_tensor_layout_coord (L:(S)layout) s x = @y. tr_tensor_layout_rel L s x y`;;

let tr_tensor_layout_leg = new_definition
 `tr_tensor_layout_leg (L:(S)layout) s =
    IMAGE (tr_tensor_layout_coord L s) (tr_tensor_layout_fmt L)`;;

let TR_TENSOR_LAYOUT_REL_COORD = prove
 (`!(L:(S)layout) s x.
     x IN tr_tensor_layout_fmt L
     ==> tr_tensor_layout_coord L s x IN tr_tensor_layout_fmt L /\
         tr_tensor_layout_rel L s x (tr_tensor_layout_coord L s x)`,
  ASM_SMT_TAC[tr_tensor_layout_coord; TR_TENSOR_LAYOUT_REFL;
              TR_TENSOR_LAYOUT_REL_IN]);;

let TR_TENSOR_LAYOUT_COORD_EQ_IFF = prove
 (`!(L:(S)layout) s x y.
     x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
     ==> (tr_tensor_layout_coord L s x = tr_tensor_layout_coord L s y <=>
          tr_tensor_layout_rel L s x y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_LAYOUT_REL_COORD; TR_TENSOR_LAYOUT_SYMM;
                  TR_TENSOR_LAYOUT_TRANS];
    DISCH_TAC THEN REWRITE_TAC[tr_tensor_layout_coord] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_MESON_TAC[TR_TENSOR_LAYOUT_REL_EQ]]);;

let TR_TENSOR_LAYOUT_AT_COORD = prove
 (`!(L:(S)layout) s. tr_tensor_layout_at L s (tr_tensor_layout_coord L s)`,
  REWRITE_TAC[tr_tensor_layout_at] THEN
  MESON_TAC[TR_TENSOR_LAYOUT_COORD_EQ_IFF; TR_TENSOR_LAYOUT_REL_IN]);;

let TR_TENSOR_LAYOUT_COORD_OUT = prove
 (`!(L:(S)layout) s z.
     z IN tr_tensor_layout_leg L s
     ==> z IN tr_tensor_layout_fmt L /\ tr_tensor_layout_coord L s z = z`,
  ASM_SMT_TAC[tr_tensor_layout_leg; IN_IMAGE; TR_TENSOR_LAYOUT_REL_COORD;
    TR_TENSOR_LAYOUT_COORD_EQ_IFF]);;

let TR_TENSOR_LAYOUT_LEG_SUBSET = prove
 (`!(L:(S)layout) s.
     tr_tensor_layout_leg L s SUBSET tr_tensor_layout_fmt L /\
     FINITE (tr_tensor_layout_leg L s)`,
  MESON_TAC[SUBSET; TR_TENSOR_LAYOUT_COORD_OUT; FINITE_SUBSET;
            TR_TENSOR_LAYOUT_FINITE]);;

let TR_TENSOR_LAYOUT_COORD_IN_LEG = prove
 (`!(L:(S)layout) s x.
     x IN tr_tensor_layout_fmt L
     ==> tr_tensor_layout_coord L s x IN tr_tensor_layout_leg L s`,
  REWRITE_TAC[tr_tensor_layout_leg] THEN SET_TAC[]);;

let TR_TENSOR_LAYOUT_LEG_EQ_EMPTY = prove
 (`!(L:(S)layout) s.
     tr_tensor_layout_leg L s = {} <=> tr_tensor_layout_fmt L = {}`,
  REWRITE_TAC[tr_tensor_layout_leg; IMAGE_EQ_EMPTY]);;

let TR_TENSOR_LAYOUT_AT_LIFT_COORD = prove
 (`!(L:(S)layout) s (f:idx->A) x.
     tr_tensor_layout_at L s f /\ x IN tr_tensor_layout_fmt L
     ==> f (tr_tensor_layout_coord L s x) = f x`,
  REWRITE_TAC[tr_tensor_layout_at] THEN
  MESON_TAC[TR_TENSOR_LAYOUT_REL_COORD; TR_TENSOR_LAYOUT_SYMM]);;

let tr_tensor_layout_leg_equiv_on = new_definition
 `tr_tensor_layout_leg_equiv_on (L:(S)layout) (B:S->bool) x =
    ixfun B (\s. tr_tensor_layout_coord L s x)`;;

let TR_TENSOR_LAYOUT_LEG_EQUIV_ON_APPLY = prove
 (`!(L:(S)layout) B x s.
     FINITE B /\ s IN B
     ==> ixapp B (tr_tensor_layout_leg_equiv_on L B x) s =
         tr_tensor_layout_coord L s x`,
  SIMP_TAC[tr_tensor_layout_leg_equiv_on; TR_BASIC_IXAPP_IXFUN]);;

let TR_TENSOR_LAYOUT_LEG_EQUIV_ON = prove
 (`!(L:(S)layout) B.
     FINITE B /\ tr_tensor_layout_supp L SUBSET B /\
     ~(tr_tensor_layout_fmt L = {})
     ==> BIJ (tr_tensor_layout_leg_equiv_on L B) (tr_tensor_layout_fmt L)
             (ixpi B (\s. tr_tensor_layout_leg L s))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BIJ; INJ; SURJ; tr_tensor_layout_leg_equiv_on; TR_BASIC_IXFUN_IN_IXPI;
    TR_TENSOR_LAYOUT_COORD_IN_LEG; TR_BASIC_IXFUN_EQ] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SEPARATE; TR_TENSOR_LAYOUT_COORD_EQ_IFF;
      TR_TENSOR_LAYOUT_REL_OF_NOT_MEM];
    ALL_TAC] THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPI] THEN
  X_GEN_TAC `g:S->idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x0:idx` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPECL [`L:(S)layout`; `\s:S. if s IN B then (g:S->idx) s else x0`]
    TR_TENSOR_LAYOUT_GLUE) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_COORD_OUT; TR_TENSOR_LAYOUT_COORD_EQ_IFF]);;

let TR_TENSOR_LAYOUT_LOCAL_LEG_EQUIV_ON = prove
 (`!(L:(S)layout) B.
     FINITE B
     ==> tr_tensor_layout_local L
           (tr_tensor_layout_pi B (\s. tr_tensor_layout_atom s
                                         (tr_tensor_layout_leg L s)))
           (tr_tensor_layout_leg_equiv_on L B)`,
  ASM_SMT_TAC[tr_tensor_layout_local; tr_tensor_layout_leg_equiv_on;
    TR_TENSOR_LAYOUT_REL_PI_FUN; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_TENSOR_LAYOUT_LEG_SUBSET; TR_TENSOR_LAYOUT_COORD_IN_LEG;
    TR_TENSOR_LAYOUT_REL_IN; TR_TENSOR_LAYOUT_COORD_EQ_IFF]);;
