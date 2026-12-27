(* ========================================================================= *)
(* Holding of a label signal at a site of the plane (rh_view_holds), the     *)
(* closure of the relation rh_view_has of a view under local computation     *)
(* (combine) and convexity (segment), and holding on a set of sites          *)
(* (rh_view_holds_on), with their calculus.                                  *)
(*                                                                           *)
(* Encoding. Views are those of Tensor/rh_price_view_defs.ml, with sites in  *)
(* the plane: V:(real^2)view, whose carrier D = rh_view_carrier V is the set *)
(* of labels. A signal is a function x:idx->A for any type A, used on D      *)
(* only. The rules of holding quantify over the target type of the signals   *)
(* (combine takes signals of three types), which a HOL inductive             *)
(* definition cannot do. Since every rule only looks at the fibres of the    *)
(* signals on D, the inductive definition is made on one fixed target        *)
(* type, the class functions c:idx->(idx->bool):                             *)
(*   rh_view_holds_base V s c (rules RH_VIEW_HOLDS_BASE_RULES: has; combine  *)
(*   with the fibre condition for labels in D; segment),                     *)
(* and holding of a signal of any type is                                    *)
(*   rh_view_holds V s x <=> there is c with rh_view_holds_base V s c whose  *)
(*   fibres on D refine those of x.                                          *)
(* The class function e |-> the set of labels of D with the same value of x  *)
(* realizes any fibre partition on D (RH_VIEW_HOLDS_CLASS), and the rules    *)
(* hold for signals of any types (RH_VIEW_HAS_HOLDS, RH_VIEW_HOLDS_COMBINE,  *)
(* RH_VIEW_HOLDS_SEGMENT); a proof by induction on holding is a rule         *)
(* induction on rh_view_holds_base (RH_VIEW_HOLDS_BASE_INDUCT), with a       *)
(* property of class functions, transferred by the definition of             *)
(* rh_view_holds, RH_VIEW_HOLDS_BASE_FIBER and RH_VIEW_HOLDS_OF_FIBER.       *)
(*                                                                           *)
(* The comap of V along f is rh_view_comap Y V f with Y the carrier of the   *)
(* target view (in RH_VIEW_HOLDS_PULL and RH_VIEW_HOLDS_PULL_CENTER this is  *)
(* the carrier of W). Conditions on labels are stated for labels in the      *)
(* carrier (RH_VIEW_HOLDS_CONGR, _OF_FIBER, _COMBINE). RH_VIEW_HOLDS_PI is   *)
(* stated over a finite index set J of any type, for ANY signal y            *)
(* determined on D by the coordinates x i, i in J (for example               *)
(* e |-> RESTRICTION J (\i. x i e), RH_VIEW_HOLDS_PI_RESTRICTION); all       *)
(* coordinates have one type A.                                              *)
(* Arithmetic priority: real (prioritize_real).                              *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 43 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/convex.ml";;
needs "Tensor/rh_price_view_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The inductive base on class functions, and holding for any signal type.   *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_HOLDS_BASE_RULES,RH_VIEW_HOLDS_BASE_INDUCT,
    RH_VIEW_HOLDS_BASE_CASES = new_inductive_definition
 `(!(V:(real^2)view) s (c:idx->idx->bool).
       rh_view_has V s c ==> rh_view_holds_base V s c) /\
  (!(V:(real^2)view) s (c1:idx->idx->bool) c2 c3.
       rh_view_holds_base V s c1 /\ rh_view_holds_base V s c2 /\
       (!e e'. e IN rh_view_carrier V /\ e' IN rh_view_carrier V /\
               c1 e = c1 e' /\ c2 e = c2 e' ==> c3 e = c3 e')
       ==> rh_view_holds_base V s c3) /\
  (!(V:(real^2)view) s t (c:idx->idx->bool) a b.
       rh_view_holds_base V s c /\ rh_view_holds_base V t c /\
       &0 <= a /\ &0 <= b /\ a + b = &1
       ==> rh_view_holds_base V (a % s + b % t) c)`;;

let rh_view_holds = new_definition
 `rh_view_holds (V:(real^2)view) (s:real^2) (x:idx->A) <=>
    ?c:idx->idx->bool.
        rh_view_holds_base V s c /\
        !e e'. e IN rh_view_carrier V /\ e' IN rh_view_carrier V /\
               c e = c e' ==> x e = x e'`;;

let rh_view_holds_on = new_definition
 `rh_view_holds_on (V:(real^2)view) (S:real^2->bool) (x:idx->A) <=>
    !s. s IN S ==> rh_view_holds V s x`;;

let RH_VIEW_HOLDS_BASE_FIBER = prove
 (`!(V:(real^2)view) s (c:idx->idx->bool) (c':idx->idx->bool).
        rh_view_holds_base V s c /\
        (!e e'. e IN rh_view_carrier V /\ e' IN rh_view_carrier V /\
                c e = c e' ==> c' e = c' e')
        ==> rh_view_holds_base V s c'`,
  ASM_SMT_TAC[RH_VIEW_HOLDS_BASE_RULES]);;

let RH_VIEW_HOLDS_CLASS_EQ = prove
 (`!(D:idx->bool) (x:idx->A) e e'.
        e IN D /\ e' IN D
        ==> ({z | z IN D /\ x z = x e} = {z | z IN D /\ x z = x e'} <=>
             x e = x e')`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

let RH_VIEW_HOLDS_CLASS = prove
 (`!(V:(real^2)view) s (x:idx->A).
        rh_view_holds V s x <=>
        rh_view_holds_base V s
          (\e. {z | z IN rh_view_carrier V /\ x z = x e})`,
  ASM_SMT_TAC[rh_view_holds; RH_VIEW_HOLDS_BASE_FIBER]);;

(* ------------------------------------------------------------------------- *)
(* The rules, for signals of any types.                                      *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_HAS_HOLDS = prove
 (`!(V:(real^2)view) s (x:idx->A). rh_view_has V s x ==> rh_view_holds V s x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_VIEW_HOLDS_CLASS] THEN
  ASM_SMT_TAC[RH_VIEW_HOLDS_BASE_RULES; rh_view_has]);;

let RH_VIEW_HOLDS_COMBINE = prove
 (`!(V:(real^2)view) s (x:idx->A) (y:idx->B) (z:idx->C).
        rh_view_holds V s x /\ rh_view_holds V s y /\
        (!e e'. e IN rh_view_carrier V /\ e' IN rh_view_carrier V /\
                x e = x e' /\ y e = y e' ==> z e = z e')
        ==> rh_view_holds V s z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_VIEW_HOLDS_CLASS] THEN STRIP_TAC THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 RH_VIEW_HOLDS_BASE_RULES)) THEN
  MAP_EVERY EXISTS_TAC
   [`\e. {w | w IN rh_view_carrier (V:(real^2)view) /\ (x:idx->A) w = x e}`;
    `\e. {w | w IN rh_view_carrier (V:(real^2)view) /\ (y:idx->B) w
      = y e}`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[RH_VIEW_HOLDS_CLASS_EQ] THEN
  ASM_SMT_TAC[]);;

let RH_VIEW_HOLDS_SEGMENT = prove
 (`!(V:(real^2)view) s t (x:idx->A) a b.
        rh_view_holds V s x /\ rh_view_holds V t x /\
        &0 <= a /\ &0 <= b /\ a + b = &1
        ==> rh_view_holds V (a % s + b % t) x`,
  ASM_SIMP_TAC[RH_VIEW_HOLDS_CLASS; RH_VIEW_HOLDS_BASE_RULES]);;

(* ------------------------------------------------------------------------- *)
(* Holding at a site: RH_VIEW_HOLDS_OF_FIBER, _MAP, _MAP2, _CONGR, _MONO,    *)
(* _COMAP, _PULL, _PI.                                                       *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_HOLDS_PAIR = prove
 (`!(V:(real^2)view) s (x:idx->A) (y:idx->B).
        rh_view_holds V s x /\ rh_view_holds V s y
        ==> rh_view_holds V s (\e. x e,y e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_COMBINE THEN
  MAP_EVERY EXISTS_TAC [`x:idx->A`; `y:idx->B`] THEN
  ASM_SIMP_TAC[PAIR_EQ]);;

let RH_VIEW_HOLDS_OF_FIBER = prove
 (`!(V:(real^2)view) s (x:idx->A) (y:idx->B).
        rh_view_holds V s x /\
        (!e e'. e IN rh_view_carrier V /\ e' IN rh_view_carrier V /\
                x e = x e' ==> y e = y e')
        ==> rh_view_holds V s y`,
  ASM_SMT_TAC[RH_VIEW_HOLDS_COMBINE]);;

let RH_VIEW_HOLDS_MAP = prove
 (`!(V:(real^2)view) s (x:idx->A) (f:A->B).
        rh_view_holds V s x ==> rh_view_holds V s (\e. f (x e))`,
  ASM_SMT_TAC[RH_VIEW_HOLDS_OF_FIBER]);;

let RH_VIEW_HOLDS_MAP2 = prove
 (`!(V:(real^2)view) s (x:idx->A) (y:idx->B) (f:A->B->C).
        rh_view_holds V s x /\ rh_view_holds V s y
        ==> rh_view_holds V s (\e. f (x e) (y e))`,
  ASM_SMT_TAC[RH_VIEW_HOLDS_COMBINE]);;

let RH_VIEW_HOLDS_CONGR = prove
 (`!(V:(real^2)view) s (x:idx->A) x'.
        rh_view_holds V s x /\
        (!e. e IN rh_view_carrier V ==> x e = x' e)
        ==> rh_view_holds V s x'`,
  ASM_SMT_TAC[RH_VIEW_HOLDS_OF_FIBER]);;

let RH_VIEW_HOLDS_LE_CARRIER = prove
 (`!(V:(real^2)view) W e.
        rh_view_le V W /\ e IN rh_view_carrier W ==> e IN rh_view_carrier V`,
  REWRITE_TAC[rh_view_le] THEN MESON_TAC[RH_VIEW_REFL; RH_VIEW_REL_IN]);;

let RH_VIEW_HOLDS_BASE_MONO = prove
 (`!(V:(real^2)view) s (c:idx->idx->bool).
        rh_view_holds_base V s c
        ==> !W. rh_view_le V W ==> rh_view_holds_base W s c`,
  MATCH_MP_TAC RH_VIEW_HOLDS_BASE_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RH_VIEW_HOLDS_BASE_RULES; rh_view_has;
     rh_view_le];
    ASM_SMT_TAC[RH_VIEW_HOLDS_BASE_RULES; RH_VIEW_HOLDS_LE_CARRIER];
    ASM_SMT_TAC[RH_VIEW_HOLDS_BASE_RULES]]);;

let RH_VIEW_HOLDS_MONO = prove
 (`!(V:(real^2)view) W s (x:idx->A).
        rh_view_holds V s x /\ rh_view_le V W ==> rh_view_holds W s x`,
  ASM_SMT_TAC[rh_view_holds; RH_VIEW_HOLDS_BASE_MONO;
    RH_VIEW_HOLDS_LE_CARRIER]);;

let RH_VIEW_HOLDS_BASE_COMAP = prove
 (`!(V:(real^2)view) s (c:idx->idx->bool).
        rh_view_holds_base V s c
        ==> !Y f. rh_view_holds_base (rh_view_comap Y V f) s (\e. c (f e))`,
  MATCH_MP_TAC RH_VIEW_HOLDS_BASE_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1 RH_VIEW_HOLDS_BASE_RULES) THEN
    ASM_SMT_TAC[rh_view_has; RH_VIEW_REL_COMAP];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 RH_VIEW_HOLDS_BASE_RULES)) THEN
    MAP_EVERY EXISTS_TAC [`\e. (c1:idx->idx->bool) ((f:idx->idx) e)`;
                          `\e. (c2:idx->idx->bool) ((f:idx->idx) e)`] THEN
    ASM_REWRITE_TAC[RH_VIEW_REL_COMAP; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[RH_VIEW_HOLDS_BASE_RULES]]);;

let RH_VIEW_HOLDS_COMAP = prove
 (`!(V:(real^2)view) Y f s (x:idx->A).
        rh_view_holds V s x
        ==> rh_view_holds (rh_view_comap Y V f) s (\e. x (f e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_holds] THEN STRIP_TAC THEN
  EXISTS_TAC `\e. (c:idx->idx->bool) ((f:idx->idx) e)` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RH_VIEW_HOLDS_BASE_COMAP];
    REWRITE_TAC[RH_VIEW_REL_COMAP; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let RH_VIEW_HOLDS_PULL = prove
 (`!(V:(real^2)view) W f s (x:idx->A).
        rh_view_holds V s x /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V f) W
        ==> rh_view_holds W s (\e. x (f e))`,
  ASM_SMT_TAC[RH_VIEW_HOLDS_MONO; RH_VIEW_HOLDS_COMAP]);;

let RH_VIEW_HOLDS_CONST = prove
 (`!(V:(real^2)view) s (x:A). rh_view_holds V s (\e:idx. x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_holds] THEN
  EXISTS_TAC `\e:idx. {}:idx->bool` THEN ASM_SIMP_TAC[RH_VIEW_HOLDS_BASE_RULES;
    rh_view_has]);;

let RH_VIEW_HOLDS_PI_RESTRICTION = prove
 (`!(V:(real^2)view) s (J:B->bool) (x:B->idx->A).
        FINITE J /\ (!i. i IN J ==> rh_view_holds V s (x i))
        ==> rh_view_holds V s (\e. RESTRICTION J (\i. x i e))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B->idx->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:(real^2)view`; `s:real^2`; `\e:idx. T`;
                   `\e. RESTRICTION {} (\i. (x:B->idx->A) i e)`]
           RH_VIEW_HOLDS_OF_FIBER) THEN
    REWRITE_TAC[RH_VIEW_HOLDS_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY];
    MAP_EVERY X_GEN_TAC [`i:B`; `J:B->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:B->idx->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:(real^2)view`; `s:real^2`; `(x:B->idx->A) i`;
                   `\e. RESTRICTION J (\j. (x:B->idx->A) j e)`;
                   `\e. RESTRICTION (i INSERT J) (\j. (x:B->idx->A) j e)`]
           RH_VIEW_HOLDS_COMBINE) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[IN_INSERT];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[IN_INSERT];
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_INSERT] THEN
      ASM_SMT_TAC[]]]);;

let RH_VIEW_HOLDS_PI = prove
 (`!(V:(real^2)view) s (J:B->bool) (x:B->idx->A) (y:idx->C).
        FINITE J /\
        (!i. i IN J ==> rh_view_holds V s (x i)) /\
        (!e e'. e IN rh_view_carrier V /\ e' IN rh_view_carrier V /\
                (!i. i IN J ==> x i e = x i e') ==> y e = y e')
        ==> rh_view_holds V s y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:(real^2)view`; `s:real^2`;
                 `\e. RESTRICTION J (\i. (x:B->idx->A) i e)`; `y:idx->C`]
         RH_VIEW_HOLDS_OF_FIBER) THEN
  ASM_SMT_TAC[RH_VIEW_HOLDS_PI_RESTRICTION; RESTRICTION]);;

let RH_VIEW_HOLDS_PULL_CENTER = prove
 (`!(V:(real^2)view) W f s (x:idx->A).
        rh_view_holds (rh_view_center V) s x /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V f) (rh_view_center W)
        ==> rh_view_holds (rh_view_center W) s (\e. x (f e))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_HOLDS_PULL THEN
  ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_CENTER]);;

let RH_VIEW_HOLDS_ZERO = prove
 (`!(V:(real^2)view) (x:idx->A). rh_view_holds (rh_view_center V) (vec 0) x`,
  ASM_SIMP_TAC[RH_VIEW_HAS_HOLDS; rh_view_has; RH_VIEW_REL_CENTER]);;

let RH_VIEW_CONVEX_HOLDS = prove
 (`!(V:(real^2)view) (x:idx->A). convex {s | rh_view_holds V s x}`,
  REWRITE_TAC[convex; IN_ELIM_THM] THEN MESON_TAC[RH_VIEW_HOLDS_SEGMENT]);;

(* ------------------------------------------------------------------------- *)
(* Holding on a set of sites.                                                *)
(* ------------------------------------------------------------------------- *)

let RH_VIEW_HOLDS_ON_PAIR = prove
 (`!(V:(real^2)view) S (x:idx->A) (y:idx->B).
        rh_view_holds_on V S x /\ rh_view_holds_on V S y
        ==> rh_view_holds_on V S (\e. x e,y e)`,
  SIMP_TAC[rh_view_holds_on; RH_VIEW_HOLDS_PAIR]);;

let RH_VIEW_HOLDS_ON_MAP = prove
 (`!(V:(real^2)view) S (x:idx->A) (f:A->B).
        rh_view_holds_on V S x ==> rh_view_holds_on V S (\e. f (x e))`,
  SIMP_TAC[rh_view_holds_on; RH_VIEW_HOLDS_MAP]);;

let RH_VIEW_HOLDS_ON_MAP2 = prove
 (`!(V:(real^2)view) S (x:idx->A) (y:idx->B) (f:A->B->C).
        rh_view_holds_on V S x /\ rh_view_holds_on V S y
        ==> rh_view_holds_on V S (\e. f (x e) (y e))`,
  SIMP_TAC[rh_view_holds_on; RH_VIEW_HOLDS_MAP2]);;

let RH_VIEW_HOLDS_ON_CONGR = prove
 (`!(V:(real^2)view) S (x:idx->A) x'.
        rh_view_holds_on V S x /\
        (!e. e IN rh_view_carrier V ==> x e = x' e)
        ==> rh_view_holds_on V S x'`,
  REWRITE_TAC[rh_view_holds_on] THEN MESON_TAC[RH_VIEW_HOLDS_CONGR]);;

let RH_VIEW_HOLDS_ON_MONO = prove
 (`!(V:(real^2)view) W S (x:idx->A).
        rh_view_holds_on V S x /\ rh_view_le V W ==> rh_view_holds_on W S x`,
  REWRITE_TAC[rh_view_holds_on] THEN MESON_TAC[RH_VIEW_HOLDS_MONO]);;

let RH_VIEW_HOLDS_ON_PULL = prove
 (`!(V:(real^2)view) W f S (x:idx->A).
        rh_view_holds_on V S x /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V f) W
        ==> rh_view_holds_on W S (\e. x (f e))`,
  REWRITE_TAC[rh_view_holds_on] THEN MESON_TAC[RH_VIEW_HOLDS_PULL]);;

let RH_VIEW_HOLDS_ON_SUBSET = prove
 (`!(V:(real^2)view) S U (x:idx->A).
        rh_view_holds_on V S x /\ U SUBSET S ==> rh_view_holds_on V U x`,
  REWRITE_TAC[rh_view_holds_on; SUBSET] THEN MESON_TAC[]);;

let RH_VIEW_HOLDS_ON_CONVEX_HULL = prove
 (`!(V:(real^2)view) S (x:idx->A).
        rh_view_holds_on V S x ==> rh_view_holds_on V (convex hull S) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_view_holds_on] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `convex hull S SUBSET {s | rh_view_holds (V:(real^2)view) s (x:idx->A)}`
  MP_TAC THENL
   [ASM_SIMP_TAC[HULL_MINIMAL; RH_VIEW_CONVEX_HOLDS; SUBSET; IN_ELIM_THM];
    REWRITE_TAC[SUBSET; IN_ELIM_THM]]);;

let RH_VIEW_HOLDS_ON_PI = prove
 (`!(V:(real^2)view) S (J:B->bool) (x:B->idx->A) (y:idx->C).
        FINITE J /\
        (!i. i IN J ==> rh_view_holds_on V S (x i)) /\
        (!e e'. e IN rh_view_carrier V /\ e' IN rh_view_carrier V /\
                (!i. i IN J ==> x i e = x i e') ==> y e = y e')
        ==> rh_view_holds_on V S y`,
  REWRITE_TAC[rh_view_holds_on] THEN ASM_SMT_TAC[RH_VIEW_HOLDS_PI]);;

let RH_VIEW_HOLDS_ON_PULL_CENTER = prove
 (`!(V:(real^2)view) W f S (x:idx->A).
        rh_view_holds_on (rh_view_center V) S x /\
        rh_view_le (rh_view_comap (rh_view_carrier W) V f) (rh_view_center W)
        ==> rh_view_holds_on (rh_view_center W) S (\e. x (f e))`,
  REWRITE_TAC[rh_view_holds_on] THEN MESON_TAC[RH_VIEW_HOLDS_PULL_CENTER]);;

let RH_VIEW_HOLDS_ON_INSERT_ZERO = prove
 (`!(V:(real^2)view) S (x:idx->A).
        rh_view_holds_on (rh_view_center V) S x
        ==> rh_view_holds_on (rh_view_center V) (vec 0 INSERT S) x`,
  REWRITE_TAC[rh_view_holds_on; IN_INSERT] THEN
  MESON_TAC[RH_VIEW_HOLDS_ZERO]);;
