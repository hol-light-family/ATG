(* ========================================================================= *)
(* Layouts of finite tensors, restrictions, pure tensors, tensor products    *)
(* and the shared-label tensors.                                             *)
(*                                                                           *)
(* Representation. A layout is a site relation on a format X: at each site   *)
(* an equivalence relation on X, separating (agreement at all sites is       *)
(* equality) and gluing (any choice of one element per site agrees at each   *)
(* site with one element). The format X is a finite subset of the universal  *)
(* index type idx of Tensor/tr_basic.ml, and a layout is an element of the   *)
(* new type (S)layout, whose elements are exactly the pairs (X,R) satisfying *)
(* tr_tensor_layout_valid: X is FINITE, R s is an equivalence relation on X  *)
(* at each site s, R s x y implies x and y are in X (the relation is         *)
(* normalized to X), separation and gluing on X.                             *)
(* Accessors: tr_tensor_layout_fmt L (the format) and tr_tensor_layout_rel L *)
(* (the site relation). Since validity is part of the type, no theorem needs *)
(* a validity hypothesis, and since the relation is normalized, layouts are  *)
(* equal iff their relations are equal (TR_TENSOR_LAYOUT_EXT).               *)
(* Note that x IN tr_tensor_layout_fmt L <=> tr_tensor_layout_rel L s x x    *)
(* for any site s (TR_TENSOR_LAYOUT_IN_FMT).                                 *)
(*                                                                           *)
(* Constructors (all through tr_tensor_layout_mk X R, which normalizes R to  *)
(* X; see TR_TENSOR_LAYOUT_MK for its validity conditions):                  *)
(*   tr_tensor_layout_atom s X, _subsingle X, _prod L M, _pi J D (J a finite *)
(*   index set of any type, D : J -> layouts), _comap Y L e (e a bijection   *)
(*   from Y onto the format of L), _map L f, _pow L n = _pi (i < n) L,       *)
(*   _wire s t X, _triple s t u X, _shared J f X.                            *)
(* Constructors with bad parameters (infinite X or J, a non-bijective e, a   *)
(* non-subsingleton X for tr_tensor_layout_subsingle) give unspecified       *)
(* layouts; their lemmas carry the corresponding hypotheses.                 *)
(*                                                                           *)
(* Tensors are functions idx -> A whose values on the format matter; every   *)
(* predicate here depends only on those values. Coefficients live in a ring  *)
(* structure k : A ring (Library/ringtheory.ml); complex coefficients are    *)
(* complex_ring, coefficients modulo q are integer_mod_ring q. Values        *)
(* outside the carrier are not excluded by the definitions; theorems that    *)
(* need them in the carrier say so.                                          *)
(*                                                                           *)
(* Argument order: the ring k first, then the sets that stand for index      *)
(* types and formats (index sets J, formats Y), then the other arguments.    *)
(*                                                                           *)
(* Notes on the statements:                                                  *)
(* - formats are finite sets of idx and FINITE is built into the layout      *)
(*   type (TR_TENSOR_LAYOUT_FINITE);                                         *)
(* - the lemmas on the site relations state membership in the format         *)
(*   explicitly (TR_TENSOR_LAYOUT_REL_ATOM and so on), and have pair or code *)
(*   forms (TR_TENSOR_LAYOUT_REL_PROD_PAIR, _REL_PI_FUN);                    *)
(* - tr_tensor_layout_pi is over a finite index set J of any type;           *)
(*   tr_tensor_layout_pow and tr_tensor_layout_shared are instances of it;   *)
(* - tr_tensor_layout_pure quantifies the local factors only on the finite   *)
(*   site set s and requires the factors and the scalar in the carrier;      *)
(* - tr_tensor_layout_res sums over the format; TR_TENSOR_LAYOUT_RES_IFF     *)
(*   restates the definition;                                                *)
(* - the wire tensor tr_tensor_wire k has no argument for the format (the    *)
(*   format is given by the layout), likewise tr_tensor_triple k and the     *)
(*   shared-label tensor tr_tensor_shared k J;                               *)
(* - tensors and index sets are named TT and J (T and I are constants).      *)
(* Arithmetic priority: num (prioritize_num).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 62 of the 63 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of layouts.                                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_layout_valid = new_definition
 `tr_tensor_layout_valid (X:idx->bool) (R:S->idx->idx->bool) <=>
    FINITE X /\
    (!s x y. R s x y ==> x IN X /\ y IN X) /\
    (!s x. x IN X ==> R s x x) /\
    (!s x y. R s x y ==> R s y x) /\
    (!s x y z. R s x y /\ R s y z ==> R s x z) /\
    (!x y. x IN X /\ y IN X /\ (!s. R s x y) ==> x = y) /\
    (!f. (!s. f s IN X) ==> ?x. x IN X /\ !s. R s x (f s))`;;

let TR_TENSOR_LAYOUT_EXISTS = prove
 (`?p:(idx->bool)#(S->idx->idx->bool). tr_tensor_layout_valid (FST p) (SND p)`,
  EXISTS_TAC `({}:idx->bool),(\(s:S) (x:idx) (y:idx). F)` THEN
  REWRITE_TAC[tr_tensor_layout_valid; FINITE_EMPTY; NOT_IN_EMPTY]);;

let TR_TENSOR_LAYOUT_TYBIJ = new_type_definition "layout"
  ("tr_tensor_layout_abs","tr_tensor_layout_rep") TR_TENSOR_LAYOUT_EXISTS;;

let tr_tensor_layout_fmt = new_definition
 `tr_tensor_layout_fmt (L:(S)layout) = FST(tr_tensor_layout_rep L)`;;

let tr_tensor_layout_rel = new_definition
 `tr_tensor_layout_rel (L:(S)layout) = SND(tr_tensor_layout_rep L)`;;

let TR_TENSOR_LAYOUT_VALID = prove
 (`!L:(S)layout.
        tr_tensor_layout_valid (tr_tensor_layout_fmt L) (tr_tensor_layout_rel L)`,
  ASM_SMT_TAC[tr_tensor_layout_fmt; tr_tensor_layout_rel; TR_TENSOR_LAYOUT_TYBIJ]);;

let TR_TENSOR_LAYOUT_FINITE = prove
 (`!L:(S)layout. FINITE (tr_tensor_layout_fmt L)`,
  SMT_TAC[TR_TENSOR_LAYOUT_VALID; tr_tensor_layout_valid]);;

let TR_TENSOR_LAYOUT_REL_IN = prove
 (`!L:(S)layout s x y.
        tr_tensor_layout_rel L s x y
        ==> x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L`,
  SMT_TAC[TR_TENSOR_LAYOUT_VALID; tr_tensor_layout_valid]);;

let TR_TENSOR_LAYOUT_REFL = prove
 (`!L:(S)layout s x. x IN tr_tensor_layout_fmt L ==> tr_tensor_layout_rel L s x x`,
  SMT_TAC[TR_TENSOR_LAYOUT_VALID; tr_tensor_layout_valid]);;

let TR_TENSOR_LAYOUT_SYMM = prove
 (`!L:(S)layout s x y.
        tr_tensor_layout_rel L s x y ==> tr_tensor_layout_rel L s y x`,
  SMT_TAC[TR_TENSOR_LAYOUT_VALID; tr_tensor_layout_valid]);;

let TR_TENSOR_LAYOUT_TRANS = prove
 (`!L:(S)layout s x y z.
        tr_tensor_layout_rel L s x y /\ tr_tensor_layout_rel L s y z
        ==> tr_tensor_layout_rel L s x z`,
  SMT_TAC[TR_TENSOR_LAYOUT_VALID; tr_tensor_layout_valid]);;

let TR_TENSOR_LAYOUT_SEPARATE = prove
 (`!L:(S)layout x y.
        x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
        (!s. tr_tensor_layout_rel L s x y)
        ==> x = y`,
  SMT_TAC[TR_TENSOR_LAYOUT_VALID; tr_tensor_layout_valid]);;

let TR_TENSOR_LAYOUT_GLUE = prove
 (`!L:(S)layout f.
        (!s. f s IN tr_tensor_layout_fmt L)
        ==> ?x. x IN tr_tensor_layout_fmt L /\
                !s. tr_tensor_layout_rel L s x (f s)`,
  SMT_TAC[TR_TENSOR_LAYOUT_VALID; tr_tensor_layout_valid]);;

let TR_TENSOR_LAYOUT_IN_FMT = prove
 (`!L:(S)layout s x. x IN tr_tensor_layout_fmt L <=> tr_tensor_layout_rel L s x x`,
  MESON_TAC[TR_TENSOR_LAYOUT_REFL; TR_TENSOR_LAYOUT_REL_IN]);;

let TR_TENSOR_LAYOUT_REL_EQ = prove
 (`!L:(S)layout s x y z.
        tr_tensor_layout_rel L s x y
        ==> (tr_tensor_layout_rel L s x z <=> tr_tensor_layout_rel L s y z)`,
  MESON_TAC[TR_TENSOR_LAYOUT_SYMM; TR_TENSOR_LAYOUT_TRANS]);;

let TR_TENSOR_LAYOUT_EXT = prove
 (`!L M:(S)layout.
        L = M <=>
        !s x y. tr_tensor_layout_rel L s x y <=> tr_tensor_layout_rel M s x y`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt (L:(S)layout) = tr_tensor_layout_fmt (M:(S)layout)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXTENSION; TR_TENSOR_LAYOUT_IN_FMT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_rel (L:(S)layout) = tr_tensor_layout_rel (M:(S)layout)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_TYBIJ; tr_tensor_layout_fmt;
    tr_tensor_layout_rel]);;

(* ------------------------------------------------------------------------- *)
(* The generic constructor.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_layout_mk = new_definition
 `tr_tensor_layout_mk (X:idx->bool) (R:S->idx->idx->bool) =
    tr_tensor_layout_abs (X,(\s x y. x IN X /\ y IN X /\ R s x y))`;;

let TR_TENSOR_LAYOUT_MK = prove
 (`!X (R:S->idx->idx->bool).
      FINITE X /\
      (!s x. x IN X ==> R s x x) /\
      (!s x y. x IN X /\ y IN X /\ R s x y ==> R s y x) /\
      (!s x y z. x IN X /\ y IN X /\ z IN X /\ R s x y /\ R s y z
                 ==> R s x z) /\
      (!x y. x IN X /\ y IN X /\ (!s. R s x y) ==> x = y) /\
      (!f. (!s. f s IN X) ==> ?x. x IN X /\ !s. R s x (f s))
      ==> tr_tensor_layout_fmt (tr_tensor_layout_mk X R) = X /\
          (!s x y. tr_tensor_layout_rel (tr_tensor_layout_mk X R) s x y <=>
                   x IN X /\ y IN X /\ R s x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_layout_fmt; tr_tensor_layout_rel;
              tr_tensor_layout_mk] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_rep(tr_tensor_layout_abs
      (X,(\s x y. x IN X /\ y IN X /\ (R:S->idx->idx->bool) s x y))) =
    (X,(\s x y. x IN X /\ y IN X /\ R s x y))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_TYBIJ; tr_tensor_layout_valid];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Atoms (everything at one site) and the layout of a subsingleton format.   *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_layout_atom = new_definition
 `tr_tensor_layout_atom (s:S) (X:idx->bool) =
    tr_tensor_layout_mk X (\t x y. t = s ==> x = y)`;;

let TR_TENSOR_LAYOUT_REL_ATOM = prove
 (`!s:S X. FINITE X
           ==> tr_tensor_layout_fmt (tr_tensor_layout_atom s X) = X /\
               !t x y. tr_tensor_layout_rel (tr_tensor_layout_atom s X) t x y <=>
                       x IN X /\ y IN X /\ (t = s ==> x = y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_layout_atom] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_MK]);;

let tr_tensor_layout_subsingle = new_definition
 `(tr_tensor_layout_subsingle:(idx->bool)->(S)layout) X =
    tr_tensor_layout_mk X (\s x y. T)`;;

let TR_TENSOR_LAYOUT_REL_SUBSINGLE = prove
 (`!X. FINITE X /\ (!x y. x IN X /\ y IN X ==> x = y)
       ==> tr_tensor_layout_fmt (tr_tensor_layout_subsingle X:(S)layout) = X /\
           !s x y. tr_tensor_layout_rel (tr_tensor_layout_subsingle X:(S)layout)
                     s x y <=> x IN X /\ y IN X`,
  ASM_SMT_TAC[tr_tensor_layout_subsingle; TR_TENSOR_LAYOUT_MK]);;

(* ------------------------------------------------------------------------- *)
(* Products, dependent products, presentation change, site maps.             *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_layout_prod = new_definition
 `tr_tensor_layout_prod (L:(S)layout) (M:(S)layout) =
    tr_tensor_layout_mk
      (ixprod (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M))
      (\s a b. tr_tensor_layout_rel L s (ixfst a) (ixfst b) /\
               tr_tensor_layout_rel M s (ixsnd a) (ixsnd b))`;;

let TR_TENSOR_LAYOUT_REL_PROD = prove
 (`!L M:(S)layout.
     tr_tensor_layout_fmt (tr_tensor_layout_prod L M) =
       ixprod (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M) /\
     !s a b. tr_tensor_layout_rel (tr_tensor_layout_prod L M) s a b <=>
             a IN ixprod (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M) /\
             b IN ixprod (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M) /\
             tr_tensor_layout_rel L s (ixfst a) (ixfst b) /\
             tr_tensor_layout_rel M s (ixsnd a) (ixsnd b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_prod] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_MK THEN
  SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE;
    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[TR_TENSOR_LAYOUT_REFL];
    MESON_TAC[TR_TENSOR_LAYOUT_SYMM];
    MESON_TAC[TR_TENSOR_LAYOUT_TRANS];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_SEPARATE; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  X_GEN_TAC `f:S->idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:(S)layout`; `\s:S. ixfst(f s)`] TR_TENSOR_LAYOUT_GLUE) THEN
  MP_TAC(ISPECL [`M:(S)layout`; `\s:S. ixsnd(f s)`] TR_TENSOR_LAYOUT_GLUE) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPROD_FST_SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:idx` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ixpair x y` THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR]);;

let TR_TENSOR_LAYOUT_REL_PROD_PAIR = prove
 (`!L M:(S)layout s x y x' y'.
     tr_tensor_layout_rel (tr_tensor_layout_prod L M) s (ixpair x y) (ixpair x' y')
     <=> tr_tensor_layout_rel L s x x' /\ tr_tensor_layout_rel M s y y'`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR;
    TR_TENSOR_LAYOUT_REL_IN]);;

let tr_tensor_layout_pi = new_definition
 `tr_tensor_layout_pi (J:B->bool) (D:B->(S)layout) =
    tr_tensor_layout_mk (ixpi J (\i. tr_tensor_layout_fmt (D i)))
      (\s x y. !i. i IN J
                   ==> tr_tensor_layout_rel (D i) s (ixapp J x i) (ixapp J y i))`;;

let TR_TENSOR_LAYOUT_REL_PI = prove
 (`!J (D:B->(S)layout).
     FINITE J
     ==> tr_tensor_layout_fmt (tr_tensor_layout_pi J D) =
           ixpi J (\i. tr_tensor_layout_fmt (D i)) /\
         !s x y. tr_tensor_layout_rel (tr_tensor_layout_pi J D) s x y <=>
                 x IN ixpi J (\i. tr_tensor_layout_fmt (D i)) /\
                 y IN ixpi J (\i. tr_tensor_layout_fmt (D i)) /\
                 !i. i IN J ==> tr_tensor_layout_rel (D i) s
                                  (ixapp J x i) (ixapp J y i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_layout_pi] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_MK THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPI; TR_TENSOR_LAYOUT_FINITE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_LAYOUT_REFL; TR_BASIC_IXAPP_IN_IXPI];
    MESON_TAC[TR_TENSOR_LAYOUT_SYMM];
    MESON_TAC[TR_TENSOR_LAYOUT_TRANS];
    ASM_SMT_TAC[TR_BASIC_IXPI_EXT; TR_TENSOR_LAYOUT_SEPARATE;
      TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  X_GEN_TAC `f:S->idx` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. ?z. i IN J
            ==> z IN tr_tensor_layout_fmt ((D:B->(S)layout) i) /\
                !s. tr_tensor_layout_rel (D i) s z (ixapp J ((f:S->idx) s) i)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RIGHT_EXISTS_IMP_THM; TR_TENSOR_LAYOUT_GLUE;
      TR_BASIC_IXAPP_IN_IXPI];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `g:B->idx`) THEN EXISTS_TAC `ixfun J (g:B->idx)` THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN]]);;

let TR_TENSOR_LAYOUT_REL_PI_FUN = prove
 (`!J (D:B->(S)layout) s f g.
     FINITE J
     ==> (tr_tensor_layout_rel (tr_tensor_layout_pi J D) s (ixfun J f) (ixfun J g)
          <=> !i. i IN J ==> tr_tensor_layout_rel (D i) s (f i) (g i))`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
    TR_TENSOR_LAYOUT_REL_IN]);;

let tr_tensor_layout_comap = new_definition
 `tr_tensor_layout_comap (Y:idx->bool) (L:(S)layout) (e:idx->idx) =
    tr_tensor_layout_mk Y (\s a b. tr_tensor_layout_rel L s (e a) (e b))`;;

let TR_TENSOR_LAYOUT_REL_COMAP = prove
 (`!Y (L:(S)layout) e.
     BIJ e Y (tr_tensor_layout_fmt L)
     ==> tr_tensor_layout_fmt (tr_tensor_layout_comap Y L e) = Y /\
         !s a b. tr_tensor_layout_rel (tr_tensor_layout_comap Y L e) s a b <=>
                 a IN Y /\ b IN Y /\ tr_tensor_layout_rel L s (e a) (e b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_layout_comap] THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_MK THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `FINITE (IMAGE (e:idx->idx) Y)` MP_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `tr_tensor_layout_fmt (L:(S)layout)` THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN ASM SET_TAC[];
      ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ]];
    ASM_MESON_TAC[TR_TENSOR_LAYOUT_REFL];
    MESON_TAC[TR_TENSOR_LAYOUT_SYMM];
    MESON_TAC[TR_TENSOR_LAYOUT_TRANS];
    ASM_MESON_TAC[TR_TENSOR_LAYOUT_SEPARATE];
    X_GEN_TAC `f:S->idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:(S)layout`; `\s:S. (e:idx->idx) ((f:S->idx) s)`]
      TR_TENSOR_LAYOUT_GLUE) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]);;

let tr_tensor_layout_map = new_definition
 `tr_tensor_layout_map (L:(S)layout) (f:S->S') =
    tr_tensor_layout_mk (tr_tensor_layout_fmt L)
      (\t x y. !s. f s = t ==> tr_tensor_layout_rel L s x y)`;;

let TR_TENSOR_LAYOUT_REL_MAP = prove
 (`!(L:(S)layout) (f:S->S').
     tr_tensor_layout_fmt (tr_tensor_layout_map L f) = tr_tensor_layout_fmt L /\
     !t x y. tr_tensor_layout_rel (tr_tensor_layout_map L f) t x y <=>
             x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
             !s. f s = t ==> tr_tensor_layout_rel L s x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_map] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_MK THEN REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[TR_TENSOR_LAYOUT_REFL];
    MESON_TAC[TR_TENSOR_LAYOUT_SYMM];
    MESON_TAC[TR_TENSOR_LAYOUT_TRANS];
    MESON_TAC[TR_TENSOR_LAYOUT_SEPARATE];
    X_GEN_TAC `g:S'->idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:(S)layout`; `\s:S. (g:S'->idx) ((f:S->S') s)`]
      TR_TENSOR_LAYOUT_GLUE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Derived layouts.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_layout_pow = new_definition
 `tr_tensor_layout_pow (L:(S)layout) n =
    tr_tensor_layout_pi {i | i < n} (\i:num. L)`;;

let tr_tensor_layout_wire = new_definition
 `tr_tensor_layout_wire (s:S) (t:S) (X:idx->bool) =
    tr_tensor_layout_prod (tr_tensor_layout_atom s X) (tr_tensor_layout_atom t X)`;;

let tr_tensor_layout_triple = new_definition
 `tr_tensor_layout_triple (s:S) (t:S) (u:S) (X:idx->bool) =
    tr_tensor_layout_prod (tr_tensor_layout_atom s X)
      (tr_tensor_layout_wire t u X)`;;

let tr_tensor_layout_shared = new_definition
 `tr_tensor_layout_shared (J:B->bool) (f:B->S) (X:idx->bool) =
    tr_tensor_layout_pi J (\i. tr_tensor_layout_atom (f i) X)`;;

let TR_TENSOR_LAYOUT_REL_POW = prove
 (`!(L:(S)layout) n.
     tr_tensor_layout_fmt (tr_tensor_layout_pow L n) =
       ixpow (tr_tensor_layout_fmt L) n /\
     !s x y. tr_tensor_layout_rel (tr_tensor_layout_pow L n) s x y <=>
             x IN ixpow (tr_tensor_layout_fmt L) n /\
             y IN ixpow (tr_tensor_layout_fmt L) n /\
             !i. i < n ==> tr_tensor_layout_rel L s
                             (ixapp {i | i < n} x i) (ixapp {i | i < n} y i)`,
  SIMP_TAC[tr_tensor_layout_pow; ixpow; TR_TENSOR_LAYOUT_REL_PI;
           FINITE_NUMSEG_LT; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Support, site-local functions, local maps.                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_layout_supp = new_definition
 `tr_tensor_layout_supp (L:(S)layout) =
    {s | ?x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L /\
               ~tr_tensor_layout_rel L s x y}`;;

let TR_TENSOR_LAYOUT_REL_OF_NOT_MEM = prove
 (`!(L:(S)layout) s x y.
        ~(s IN tr_tensor_layout_supp L) /\
        x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt L
        ==> tr_tensor_layout_rel L s x y`,
  REWRITE_TAC[tr_tensor_layout_supp; IN_ELIM_THM] THEN MESON_TAC[]);;

let tr_tensor_layout_at = new_definition
 `tr_tensor_layout_at (L:(S)layout) (s:S) (f:idx->A) <=>
    !x y. tr_tensor_layout_rel L s x y ==> f x = f y`;;

let tr_tensor_layout_local = new_definition
 `tr_tensor_layout_local (L:(S)layout) (M:(S)layout) (f:idx->idx) <=>
    !s x y. tr_tensor_layout_rel L s x y
            ==> tr_tensor_layout_rel M s (f x) (f y)`;;

let TR_TENSOR_LAYOUT_LOCAL_IN = prove
 (`!(L:(S)layout) M f x.
        tr_tensor_layout_local L M f /\ x IN tr_tensor_layout_fmt L
        ==> f x IN tr_tensor_layout_fmt M`,
  ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_IN_FMT]);;

(* ------------------------------------------------------------------------- *)
(* Pure tensors and restrictions.                                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_layout_pure = new_definition
 `tr_tensor_layout_pure (k:A ring) (L:(S)layout) (TT:idx->A) <=>
    ?s c f. FINITE s /\ c IN ring_carrier k /\
            (!i x. i IN s /\ x IN tr_tensor_layout_fmt L
                   ==> f i x IN ring_carrier k) /\
            (!i. i IN s ==> tr_tensor_layout_at L i (f i)) /\
            (!x. x IN tr_tensor_layout_fmt L
                 ==> TT x = ring_mul k c (ring_product k s (\i. f i x)))`;;

let tr_tensor_layout_res = new_definition
 `tr_tensor_layout_res (k:A ring) (L:(S)layout) (TT:idx->A) (M:(S)layout)
                       (U:idx->A) <=>
    ?f. tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
        !y. y IN tr_tensor_layout_fmt M
            ==> U y = ring_sum k (tr_tensor_layout_fmt L)
                        (\x. ring_mul k (TT x) (f (ixpair x y)))`;;

let TR_TENSOR_LAYOUT_RES_IFF = prove
 (`!k (L:(S)layout) (TT:idx->A) M U.
     tr_tensor_layout_res k L TT M U <=>
     ?f. tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
         !y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum k (tr_tensor_layout_fmt L)
                         (\x. ring_mul k (TT x) (f (ixpair x y)))`,
  REWRITE_TAC[tr_tensor_layout_res]);;

(* ------------------------------------------------------------------------- *)
(* Tensor products.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tmul = new_definition
 `tr_tensor_tmul (k:A ring) (TT:idx->A) (U:idx->A) =
    \p. ring_mul k (TT (ixfst p)) (U (ixsnd p))`;;

let tr_tensor_tpi = new_definition
 `tr_tensor_tpi (k:A ring) (J:B->bool) (TT:B->idx->A) =
    \x. ring_product k J (\i. TT i (ixapp J x i))`;;

let tr_tensor_tpow = new_definition
 `tr_tensor_tpow (k:A ring) (TT:idx->A) n =
    tr_tensor_tpi k {i | i < n} (\i:num. TT)`;;

let TR_TENSOR_TMUL_APPLY = prove
 (`(!k (TT:idx->A) U p.
       tr_tensor_tmul k TT U p = ring_mul k (TT (ixfst p)) (U (ixsnd p))) /\
   (!k (TT:idx->A) U x y.
       tr_tensor_tmul k TT U (ixpair x y) = ring_mul k (TT x) (U y))`,
  REWRITE_TAC[tr_tensor_tmul; TR_BASIC_IXPAIR]);;

let TR_TENSOR_TPI_APPLY = prove
 (`(!k J (TT:B->idx->A) x.
       tr_tensor_tpi k J TT x = ring_product k J (\i. TT i (ixapp J x i))) /\
   (!k J (TT:B->idx->A) g.
       FINITE J
       ==> tr_tensor_tpi k J TT (ixfun J g) = ring_product k J (\i. TT i (g i)))`,
  SIMP_TAC[tr_tensor_tpi] THEN ASM_SMT_TAC[RING_PRODUCT_EQ; TR_BASIC_IXAPP_IXFUN]);;

let TR_TENSOR_TPOW_APPLY = prove
 (`!k (TT:idx->A) n x.
       tr_tensor_tpow k TT n x =
       ring_product k {i | i < n} (\i. TT (ixapp {i | i < n} x i))`,
  REWRITE_TAC[tr_tensor_tpow; tr_tensor_tpi]);;

(* ------------------------------------------------------------------------- *)
(* Shared labels.                                                            *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wire = new_definition
 `tr_tensor_wire (k:A ring) =
    \p. if ixfst p = ixsnd p then ring_1 k else ring_0 k`;;

let tr_tensor_triple = new_definition
 `tr_tensor_triple (k:A ring) =
    \p. if ixfst p = ixfst (ixsnd p) /\ ixfst p = ixsnd (ixsnd p)
        then ring_1 k else ring_0 k`;;

let tr_tensor_shared = new_definition
 `tr_tensor_shared (k:A ring) (J:B->bool) =
    \p. if !i j. i IN J /\ j IN J ==> ixapp J p i = ixapp J p j
        then ring_1 k else ring_0 k`;;

let TR_TENSOR_WIRE_APPLY = prove
 (`(!k p. tr_tensor_wire (k:A ring) p =
          if ixfst p = ixsnd p then ring_1 k else ring_0 k) /\
   (!k x y. tr_tensor_wire (k:A ring) (ixpair x y) =
            if x = y then ring_1 k else ring_0 k)`,
  REWRITE_TAC[tr_tensor_wire; TR_BASIC_IXPAIR]);;

let TR_TENSOR_TRIPLE_APPLY = prove
 (`!k x y z. tr_tensor_triple (k:A ring) (ixpair x (ixpair y z)) =
             if x = y /\ x = z then ring_1 k else ring_0 k`,
  REWRITE_TAC[tr_tensor_triple; TR_BASIC_IXPAIR]);;

let TR_TENSOR_SHARED_APPLY = prove
 (`(!k J p. tr_tensor_shared (k:A ring) (J:B->bool) p =
            if !i j. i IN J /\ j IN J ==> ixapp J p i = ixapp J p j
            then ring_1 k else ring_0 k) /\
   (!k J g. FINITE J
            ==> tr_tensor_shared (k:A ring) (J:B->bool) (ixfun J g) =
                if !i j. i IN J /\ j IN J ==> g i = g j
                then ring_1 k else ring_0 k)`,
  ASM_SMT_TAC[tr_tensor_shared; TR_BASIC_IXAPP_IXFUN]);;

(* ------------------------------------------------------------------------- *)
(* Congruences, and the forms for complex coefficients (complex_ring).       *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_PI_EQ = prove
 (`!J (D:B->(S)layout) D'.
     (!i. i IN J ==> D i = D' i)
     ==> tr_tensor_layout_pi J D = tr_tensor_layout_pi J D'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_pi] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC TR_BASIC_IXPI_EQ THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]]);;

let TR_TENSOR_TPI_EQ = prove
 (`!k J (TT:B->idx->A) TT'.
     (!i x. i IN J ==> TT i x = TT' i x)
     ==> tr_tensor_tpi k J TT = tr_tensor_tpi k J TT'`,
  ASM_SMT_TAC[tr_tensor_tpi; FUN_EQ_THM; RING_PRODUCT_EQ]);;

let TR_TENSOR_TENSORS_COMPLEX = prove
 (`(!TT U. tr_tensor_tmul complex_ring TT U =
           \p. TT (ixfst p) * U (ixsnd p)) /\
   (!J (TT:B->idx->complex).
      FINITE J
      ==> tr_tensor_tpi complex_ring J TT =
          \x. cproduct J (\i. TT i (ixapp J x i))) /\
   (!TT n. tr_tensor_tpow complex_ring TT n =
           \x. cproduct {i | i < n} (\i. TT (ixapp {i | i < n} x i))) /\
   tr_tensor_wire complex_ring =
     (\p. if ixfst p = ixsnd p then Cx(&1) else Cx(&0)) /\
   tr_tensor_triple complex_ring =
     (\p. if ixfst p = ixfst (ixsnd p) /\ ixfst p = ixsnd (ixsnd p)
          then Cx(&1) else Cx(&0)) /\
   (!J:B->bool.
      tr_tensor_shared complex_ring J =
      \p. if !i j. i IN J /\ j IN J ==> ixapp J p i = ixapp J p j
          then Cx(&1) else Cx(&0))`,
  SIMP_TAC[tr_tensor_tmul; tr_tensor_tpi; tr_tensor_tpow; tr_tensor_wire;
           tr_tensor_triple; tr_tensor_shared; COMPLEX_RING_CLAUSES;
           COMPLEX_RING_PRODUCT; FINITE_NUMSEG_LT]);;

let TR_TENSOR_LAYOUT_RES_COMPLEX = prove
 (`!(L:(S)layout) TT M U.
     tr_tensor_layout_res complex_ring L TT M U <=>
     ?f. tr_tensor_layout_pure complex_ring (tr_tensor_layout_prod L M) f /\
         !y. y IN tr_tensor_layout_fmt M
             ==> U y = vsum (tr_tensor_layout_fmt L) (\x. TT x * f (ixpair x y))`,
  SIMP_TAC[tr_tensor_layout_res; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM;
           TR_TENSOR_LAYOUT_FINITE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SIGNS_PRODUCT_BIJ_LEMMA = prove
 (`!(k:A ring) (e:K->K) s (h:K->A).
        BIJ e s s ==> ring_product k s h = ring_product k s (\j. h (e j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (e:K->K) s = s` (fun th -> GEN_REWRITE_TAC
    (LAND_CONV o ONCE_DEPTH_CONV) [SYM th]) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[o_DEF]]);;
