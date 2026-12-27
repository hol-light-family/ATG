(* ========================================================================= *)
(* Generic points for a nonarchimedean absolute value with dense value       *)
(* group: an ultrafilter of tuples of units whose absolute values tend to    *)
(* prescribed radii and along which the monomials are orthogonal (the        *)
(* absolute value of a polynomial is eventually the maximum of those of its  *)
(* terms).                                                                   *)
(*                                                                           *)
(*   beal_gauss_orthogonal k nu v u x w  the monomials in the variables nu   *)
(*                                       are orthogonal along u (x the       *)
(*                                       points, w the log radii)            *)
(*   BEAL_GAUSS_GENERIC                  a point of a space as the limit of  *)
(*                                       a dense family along an ultrafilter *)
(*   BEAL_GAUSS_DENSE_NEQ                two affine functions of the weights *)
(*                                       differ on a dense set               *)
(*   BEAL_GAUSS_ORTHOGONAL_TYPED, _VARIABLE_LIM, _MON_LIM, _DOM              *)
(*                                       the four conjuncts of               *)
(*                                       beal_gauss_orthogonal               *)
(*   BEAL_GAUSS_ORTHOGONAL_EVAL          the ultrafilter of generic points,  *)
(*                                       for the variables (:U)              *)
(*   BEAL_GAUSS_ORTHOGONAL_COMAP         orthogonality passes to a set of    *)
(*                                       variables mapped injectively into   *)
(*                                       the given one                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Variables, exponents, monomials: Beal/beal_gauss_monomial.ml. The set   *)
(*   of the variables is nu:V->bool, an argument of beal_gauss_orthogonal    *)
(*   after the field k; the points are x:I->V->A, along a net u:(I)net.      *)
(* - beal_gauss_orthogonal is a conjunction of four conditions. The first    *)
(*   is the typing of x, in an eventual form: for the index type of          *)
(*   BEAL_GAUSS_ORTHOGONAL_EVAL (below) only the indices of a set of the     *)
(*   ultrafilter are tuples of units. The other three conjuncts speak of     *)
(*   eventual properties only.                                               *)
(* - BEAL_GAUSS_ORTHOGONAL_DOM: D is a finite set of multi-indices of nu, a  *)
(*   a function with values in the carrier on D, and d IN D; the sum over D  *)
(*   is ring_sum k D.                                                        *)
(* - Topology: a space is a topology top:(X)topology with points topspace    *)
(*   top; s is open: open_in top s; s is dense: top closure_of s = topspace  *)
(*   top (for a family, its image); f tends to x along u: limit top f x u;   *)
(*   the product topology on the functions U->real is product_topology (:U)  *)
(*   (\j. euclideanreal), whose points are all functions U->real.            *)
(* - Units: ring_unit k x (in a field: nonzero elements of the carrier), as  *)
(*   in Beal/beal_degree_singular_values.ml. That the value group is dense   *)
(*   is written out: every real is within e of some log (v x), x a unit      *)
(*   (v x is positive there).                                                *)
(* - BEAL_GAUSS_GENERIC: the family is indexed by a set t:I->bool (the       *)
(*   proof of BEAL_GAUSS_ORTHOGONAL_EVAL needs the unit-valued functions     *)
(*   inside the type U->A); the ultrafilter contains t.                      *)
(* - BEAL_GAUSS_ORTHOGONAL_EVAL: the index type is U->A; the ultrafilter     *)
(*   contains the set of the functions all of whose values are units         *)
(*   (second conjunct of the conclusion). A statement for the sets of        *)
(*   variables of ALL types inside the existential cannot be said in HOL;    *)
(*   there are two statements: BEAL_GAUSS_ORTHOGONAL_EVAL gives the          *)
(*   ultrafilter with orthogonality for the variables (:U), and              *)
(*   BEAL_GAUSS_ORTHOGONAL_COMAP transports orthogonality along a map e      *)
(*   that is injective on a set nu of ANY type V and maps it into the        *)
(*   variables. Together they give orthogonality for every type V with the   *)
(*   SAME ultrafilter (Beal/beal_gauss_extend.ml uses it at the variables    *)
(*   (:real#num) and at all finite nu).                                      *)
(* - Typing hypotheses: field k, exponents with monomial nu d.               *)
(* Inputs: Beal/beal_gauss_monomial.ml; Tensor/lib_nets.ml and               *)
(* ANT/dedekind_absolute.ml through the preludes; Multivariate/metric.ml.    *)
(* Used in Beal/beal_gauss_interpolate.ml                                    *)
(* (BEAL_GAUSS_ORTHOGONAL_INTERPOLATE) and Beal/beal_gauss_extend.ml         *)
(* (BEAL_GAUSS_POLY_UPPER, _POLY_LOWER, BEAL_GAUSS_FRACTION_UPPER,           *)
(* BEAL_GAUSS_EXTEND_EXTENDING).                                             *)
(* Lemmas: BEAL_GAUSS_GENERIC_EXPONENT_IMAGE, _EXPONENT_IMAGE_EXISTS (for    *)
(* the transport), BEAL_GAUSS_GENERIC_DENSE_INTER, _WT_SHIFT, _LIM_EXP,      *)
(* _DENSE_UNITS, _OPEN_NEQ, _ULTRA_SUM, _LOG_LEMMA;                          *)
(* BEAL_GAUSS_GENERIC_MON_LOG of Beal/beal_gauss_monomial.ml.                *)
(* Proofs. BEAL_GAUSS_GENERIC: the filter is the net of the sets             *)
(* {i | i IN t /\ f i IN s /\ f i IN w} (s dense open, w open around x); it  *)
(* needs LIB_ULTRAFILTER_EXISTS (Tensor/lib_nets.ml). BEAL_GAUSS_DENSE_NEQ   *)
(* moves one coordinate of a point of a basic open set (density in the       *)
(* product topology is by basic open sets, OPEN_IN_PRODUCT_TOPOLOGY_ALT).    *)
(* In BEAL_GAUSS_ORTHOGONAL_EVAL the density of the unit-valued tuples       *)
(* needs no finiteness (every coordinate is chosen), and the dominant term   *)
(* of a sum is found by BEAL_GAUSS_GENERIC_ULTRA_SUM (from                   *)
(* NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LT of ANT/dedekind_absolute.ml).   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_monomial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two topological lemmas.                                                   *)
(* ------------------------------------------------------------------------- *)

(* The intersection of a dense open set and a dense set is dense *)
let BEAL_GAUSS_GENERIC_DENSE_INTER = prove
 (`!(top:(X)topology) s s'.
        open_in top s /\ top closure_of s = topspace top /\
        top closure_of s' = topspace top
        ==> top closure_of (s INTER s') = topspace top`,
  MESON_TAC[CLOSURE_OF_OPEN_IN_INTER_CLOSURE_OF; CLOSURE_OF_RESTRICT;
            INTER_COMM]);;

(* A point of a space is the limit of a dense family along an ultrafilter    *)
(* that eventually enters every dense open set                               *)
let BEAL_GAUSS_GENERIC = prove
 (`!(top:(X)topology) (f:I->X) t x.
        (!i. i IN t ==> f i IN topspace top) /\
        top closure_of (IMAGE f t) = topspace top /\
        x IN topspace top
        ==> ?u. lib_ultrafilter u /\ eventually (\i. i IN t) u /\
                limit top f x u /\
                !s. open_in top s /\ top closure_of s = topspace top
                    ==> eventually (\i. f i IN s) u`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `fb = {p | ?s w. open_in (top:(X)topology) s /\
                    top closure_of s = topspace top /\
                    open_in top w /\ x IN w /\
                    p = {i | i IN t /\ (f:I->X) i IN s /\ f i IN w}}` THEN
  SUBGOAL_THEN
   `!p q:I->bool. p IN fb /\ q IN fb ==> p INTER q IN fb`
  ASSUME_TAC THENL
   [EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s1:X->bool` (X_CHOOSE_THEN `w1:X->bool`
        STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `s2:X->bool` (X_CHOOSE_THEN `w2:X->bool`
        STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`s1 INTER s2:X->bool`; `w1 INTER w2:X->bool`] THEN
    ASM_SIMP_TAC[OPEN_IN_INTER; BEAL_GAUSS_GENERIC_DENSE_INTER; IN_INTER;
      EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s w. open_in (top:(X)topology) s /\ top closure_of s = topspace top /\
          open_in top w /\ x IN w
          ==> {i | i IN t /\ (f:I->X) i IN s /\ f i IN w} IN fb`
  ASSUME_TAC THENL
   [EXPAND_TAC "fb" THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~trivial_limit (lib_net_of (fb:(I->bool)->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[trivial_limit; LIB_EVENTUALLY_NET_OF;
      TAUT `~(a \/ b) <=> ~a /\ ~b`; NOT_EXISTS_THM;
      TAUT `~(a /\ b) <=> a ==> ~b`] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_TOPSPACE; CLOSURE_OF_TOPSPACE];
      ALL_TAC] THEN
    X_GEN_TAC `p:I->bool` THEN EXPAND_TAC "fb" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:X->bool` (X_CHOOSE_THEN `w:X->bool`
        STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `?i. i IN t /\ (f:I->X) i IN s /\ f i IN w` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]] THEN
    UNDISCH_TAC `(top:(X)topology) closure_of s = topspace top` THEN
    REWRITE_TAC[DENSE_INTERSECTS_OPEN] THEN
    DISCH_THEN(MP_TAC o SPEC `w:X->bool`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `(top:(X)topology) closure_of (IMAGE (f:I->X) t) = topspace top` THEN
    REWRITE_TAC[DENSE_INTERSECTS_OPEN] THEN
    DISCH_THEN(MP_TAC o SPEC `s INTER w:X->bool`) THEN
    ASM_SMT_TAC[OPEN_IN_INTER; IN_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIB_ULTRAFILTER_EXISTS) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:(I)net` THEN
  ASM_SIMP_TAC[lib_tendsto; ETA_AX; LIB_EVENTUALLY_NET_OF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[limit] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_TOPSPACE; CLOSURE_OF_TOPSPACE];
    ASM_SMT_TAC[OPEN_IN_TOPSPACE; CLOSURE_OF_TOPSPACE];
    ASM_SMT_TAC[OPEN_IN_TOPSPACE]]);;

(* The weight of an exponent vector after moving one coordinate of the       *)
(* weights (for BEAL_GAUSS_DENSE_NEQ)                                        *)
let BEAL_GAUSS_GENERIC_WT_SHIFT = prove
 (`!(nu:V->bool) d (e:V->U) x j r.
        monomial nu d /\ j IN nu /\
        (!j j'. j IN nu /\ j' IN nu /\ e j = e j' ==> j = j')
        ==> beal_gauss_wt d
              (\j'. (\i. if i = e j then x i + r else x i) (e j')) =
            beal_gauss_wt d (\j'. x (e j')) + &(d j) * r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[monomial; beal_gauss_wt] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (monomial_vars (d:V->num))
        (\j'. &(d j') * (x:U->real) ((e:V->U) j') +
              (if j' = j then &(d j) * r else &0))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ];
    ASM_SIMP_TAC[SUM_ADD; SUM_DELTA] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg (concl th))) THEN
    REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_LZERO]]);;

(* Two affine functions of the weights with different exponent vectors       *)
(* differ on a dense set                                                     *)
let BEAL_GAUSS_DENSE_NEQ = prove
 (`!(nu:V->bool) d d' c c' (e:V->U).
        monomial nu d /\ monomial nu d' /\ ~(d = d') /\
        (!j j'. j IN nu /\ j' IN nu /\ e j = e j' ==> j = j')
        ==> product_topology (:U) (\j. euclideanreal) closure_of
              {x | ~(beal_gauss_wt d (\j. x (e j)) + c =
                     beal_gauss_wt d' (\j. x (e j)) + c')} =
            topspace (product_topology (:U) (\j. euclideanreal))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DENSE_INTERSECTS_OPEN] THEN
  X_GEN_TAC `t:(U->real)->bool` THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_TAC `x:U->real`)) THEN
  REWRITE_TAC[OPEN_IN_PRODUCT_TOPOLOGY_ALT] THEN
  DISCH_THEN(MP_TAC o SPEC `x:U->real`) THEN ASM_REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:U->real->bool` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC
   `beal_gauss_wt (d:V->num) (\j. (x:U->real) ((e:V->U) j)) + c =
    beal_gauss_wt d' (\j. x (e j)) + c'`
  THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN `?j:V. j IN nu /\ ~((d:V->num) j = d' j)`
   (X_CHOOSE_THEN `j:V` STRIP_ASSUME_TAC)
  THENL
   [UNDISCH_TAC `~(d:V->num = d')` THEN REWRITE_TAC[FUN_EQ_THM;
      NOT_FORALL_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `j:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [monomial; monomial_vars; SUBSET; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?r. &0 < r /\
        !y. abs(y - (x:U->real) ((e:V->U) j)) < r ==> y IN (u:U->real->bool) (e j)`
   (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)
  THENL
   [ASM_SMT_TAC[REAL_OPEN_IN; real_open; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  EXISTS_TAC `\i. if i = (e:V->U) j then (x:U->real) i + r / &2 else x i` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`nu:V->bool`; `d:V->num`; `e:V->U`; `x:U->real`; `j:V`;
                   `r / &2`] BEAL_GAUSS_GENERIC_WT_SHIFT) THEN
    MP_TAC(ISPECL [`nu:V->bool`; `d':V->num`; `e:V->U`; `x:U->real`; `j:V`;
                   `r / &2`] BEAL_GAUSS_GENERIC_WT_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(w + a) + c:real = (w + c) + a`] THEN
    ASM_SMT_TAC[REAL_EQ_ADD_LCANCEL; REAL_EQ_MUL_RCANCEL];
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* Orthogonality of the monomials along a filter.                            *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_orthogonal = new_definition
 `beal_gauss_orthogonal (k:A ring) (nu:V->bool) (v:A->real) (u:(I)net)
                        (x:I->V->A) (w:V->real) <=>
    eventually (\i. !j. j IN nu ==> x i j IN ring_carrier k) u /\
    (!j. j IN nu ==> ((\i. v (x i j)) ---> exp (w j)) u) /\
    (!d. monomial nu d
         ==> ((\i. v (beal_gauss_mon k d (x i))) --->
              exp (beal_gauss_wt d w)) u) /\
    (!D a d c.
        FINITE D /\ (!t. t IN D ==> monomial nu t) /\
        (!t. t IN D ==> a t IN ring_carrier k) /\
        d IN D /\ c < exp (beal_gauss_wt d w) * v (a d)
        ==> eventually
             (\i. c < v (ring_sum k D
                          (\t. ring_mul k (beal_gauss_mon k t (x i)) (a t))))
             u)`;;

(* The typing of x, eventually *)
let BEAL_GAUSS_ORTHOGONAL_TYPED = prove
 (`!(k:A ring) (nu:V->bool) v (u:(I)net) x w.
        beal_gauss_orthogonal k nu v u x w
        ==> eventually (\i. !j. j IN nu ==> x i j IN ring_carrier k) u`,
  SIMP_TAC[beal_gauss_orthogonal]);;

let BEAL_GAUSS_ORTHOGONAL_VARIABLE_LIM = prove
 (`!(k:A ring) (nu:V->bool) v (u:(I)net) x w j.
        beal_gauss_orthogonal k nu v u x w /\ j IN nu
        ==> ((\i. v (x i j)) ---> exp (w j)) u`,
  SIMP_TAC[beal_gauss_orthogonal]);;

let BEAL_GAUSS_ORTHOGONAL_MON_LIM = prove
 (`!(k:A ring) (nu:V->bool) v (u:(I)net) x w d.
        beal_gauss_orthogonal k nu v u x w /\ monomial nu d
        ==> ((\i. v (beal_gauss_mon k d (x i))) --->
             exp (beal_gauss_wt d w)) u`,
  SIMP_TAC[beal_gauss_orthogonal]);;

let BEAL_GAUSS_ORTHOGONAL_DOM = prove
 (`!(k:A ring) (nu:V->bool) v (u:(I)net) x w D a d c.
        beal_gauss_orthogonal k nu v u x w /\
        FINITE D /\ (!t. t IN D ==> monomial nu t) /\
        (!t. t IN D ==> a t IN ring_carrier k) /\
        d IN D /\ c < exp (beal_gauss_wt d w) * v (a d)
        ==> eventually
             (\i. c < v (ring_sum k D
                          (\t. ring_mul k (beal_gauss_mon k t (x i)) (a t))))
             u`,
  ASM_SIMP_TAC[beal_gauss_orthogonal]);;

(* Two lemmas for the transport: an exponent vector on nu has an image       *)
(* under an injection e, with the same monomials and weights                 *)
let BEAL_GAUSS_GENERIC_EXPONENT_IMAGE = prove
 (`!(k:A ring) (mu:U->bool) (nu:V->bool) (e:V->U) d d'.
        (!j. j IN nu ==> e j IN mu) /\
        (!j j'. j IN nu /\ j' IN nu /\ e j = e j' ==> j = j') /\
        monomial nu d /\
        monomial_vars d' = IMAGE e (monomial_vars d) /\
        (!j. j IN nu ==> d' (e j) = d j)
        ==> monomial mu d' /\
            (!y. beal_gauss_mon k d' y = beal_gauss_mon k d (\j. y (e j))) /\
            (!w. beal_gauss_wt d' w = beal_gauss_wt d (\j. w (e j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [monomial]) THEN
  ASM_SIMP_TAC[monomial; beal_gauss_mon; beal_gauss_wt; FINITE_IMAGE] THEN
  SUBGOAL_THEN
   `!j j'. j IN monomial_vars (d:V->num) /\ j' IN monomial_vars d /\
           (e:V->U) j = e j' ==> j = j'`
   (fun th -> REWRITE_TAC[MATCH_MP RING_PRODUCT_IMAGE th;
                          MATCH_MP SUM_IMAGE th])
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    ASM_SMT_TAC[RING_PRODUCT_EQ; o_THM];
    ASM_SMT_TAC[SUM_EQ; o_THM]]);;

let BEAL_GAUSS_GENERIC_EXPONENT_IMAGE_EXISTS = prove
 (`!(nu:V->bool) (e:V->U) d.
        (!j j'. j IN nu /\ j' IN nu /\ e j = e j' ==> j = j') /\
        monomial nu d
        ==> ?d'. monomial_vars d' = IMAGE e (monomial_vars d) /\
                 (!j. j IN nu ==> d' (e j) = d j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INJECTIVE_ON_LEFT_INVERSE; monomial] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `e':U->V`) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\j':U. if j' IN IMAGE (e:V->U) nu then (d:V->num) (e' j') else 0` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; monomial_vars; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `j':U` THEN EQ_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `j:V` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(j:V) IN nu` ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; monomial_vars; IN_ELIM_THM]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE]]);;

(* Orthogonality passes to a set of variables that is mapped injectively     *)
(* into the given one (see the head comment)                                 *)
let BEAL_GAUSS_ORTHOGONAL_COMAP = prove
 (`!(k:A ring) (mu:U->bool) (nu:V->bool) v (u:(I)net) x w (e:V->U).
        beal_gauss_orthogonal k mu v u x w /\
        (!j. j IN nu ==> e j IN mu) /\
        (!j j'. j IN nu /\ j' IN nu /\ e j = e j' ==> j = j')
        ==> beal_gauss_orthogonal k nu v u (\i j. x i (e j)) (\j. w (e j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`nu:V->bool`; `e:V->U`]
         BEAL_GAUSS_GENERIC_EXPONENT_IMAGE_EXISTS) THEN
  ASM_REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `tf:(V->num)->(U->num)`) THEN
  SUBGOAL_THEN
   `!d. monomial nu d
        ==> monomial mu ((tf:(V->num)->(U->num)) d) /\
            (!y. beal_gauss_mon (k:A ring) (tf d) y =
                 beal_gauss_mon k d (\j. y ((e:V->U) j))) /\
            (!w. beal_gauss_wt (tf d) w = beal_gauss_wt d (\j. w (e j)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_GENERIC_EXPONENT_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d1 d2. monomial (nu:V->bool) d1 /\ monomial nu d2 /\
            (tf:(V->num)->(U->num)) d1 = tf d2
            ==> d1 = d2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:V` THEN
    ASM_CASES_TAC `(j:V) IN nu` THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [monomial; monomial_vars; SUBSET; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_orthogonal] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_ORTHOGONAL_TYPED; EVENTUALLY_MONO];
    ASM_SMT_TAC[BEAL_GAUSS_ORTHOGONAL_VARIABLE_LIM];
    X_GEN_TAC `d:V->num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `mu:U->bool`; `v:A->real`; `u:(I)net`;
                   `x:I->U->A`; `w:U->real`;
                   `(tf:(V->num)->(U->num)) d`]
           BEAL_GAUSS_ORTHOGONAL_MON_LIM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`tf:(V->num)->(U->num)`; `D:(V->num)->bool`]
         INJECTIVE_ON_LEFT_INVERSE) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:(U->num)->(V->num)`) THEN
  MP_TAC(ISPECL [`k:A ring`; `mu:U->bool`; `v:A->real`; `u:(I)net`;
                 `x:I->U->A`; `w:U->real`;
                 `IMAGE (tf:(V->num)->(U->num)) D`;
                 `\t:U->num. (a:(V->num)->A) (g t)`;
                 `(tf:(V->num)->(U->num)) d`; `c:real`]
         BEAL_GAUSS_ORTHOGONAL_DOM) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; FUN_IN_IMAGE] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RING_SUM_IMAGE; RING_SUM_EQ; o_THM]);;

(* The exponential of a limit *)
let BEAL_GAUSS_GENERIC_LIM_EXP = prove
 (`!(net:(I)net) g l.
        (g ---> l) net ==> ((\i. exp (g i)) ---> exp l) net`,
  ASM_SMT_TAC[REALLIM_REAL_CONTINUOUS_FUNCTION; REAL_CONTINUOUS_AT_EXP]);;

(* The logarithms of the absolute values of the unit-valued tuples are       *)
(* dense in the product topology                                             *)
let BEAL_GAUSS_GENERIC_DENSE_UNITS = prove
 (`!(k:A ring) v.
        (!y e. &0 < e ==> ?x. ring_unit k x /\ abs (log (v x) - y) < e)
        ==> product_topology (:U) (\j. euclideanreal) closure_of
              (IMAGE (\(i:U->A) j. log (v (i j)))
                     {i | !j. ring_unit k (i j)}) =
            topspace (product_topology (:U) (\j. euclideanreal))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DENSE_INTERSECTS_OPEN] THEN
  X_GEN_TAC `s:(U->real)->bool` THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_TAC `y:U->real`)) THEN
  REWRITE_TAC[OPEN_IN_PRODUCT_TOPOLOGY_ALT] THEN
  DISCH_THEN(MP_TAC o SPEC `y:U->real`) THEN ASM_REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:U->real->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j:U. ?x:A. ring_unit k x /\ log (v x) IN (u:U->real->bool) j`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_OPEN_IN; real_open; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:U->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\j:U. log ((v:A->real) (xs j))` THEN
  REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL_UNIV]]);;

(* The set where two affine functions of the weights differ is open          *)
let BEAL_GAUSS_GENERIC_OPEN_NEQ = prove
 (`!(d:U->num) d' c c'.
        monomial (:U) d /\ monomial (:U) d'
        ==> open_in (product_topology (:U) (\j. euclideanreal))
              {x | ~(beal_gauss_wt d x + c = beal_gauss_wt d' x + c')}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:U->real. (beal_gauss_wt d x + c) - (beal_gauss_wt d' x + c')`;
    `product_topology (:U) (\j:U. euclideanreal)`; `euclideanreal`;
    `{z:real | ~(z = &0)}`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
     ASM_SMT_TAC[CONTINUOUS_MAP_REAL_ADD; CONTINUOUS_MAP_REAL_CONST;
       BEAL_GAUSS_CONTINUOUS_WT];
      REWRITE_TAC[GSYM REAL_OPEN_IN; real_open; IN_ELIM_THM] THEN
      X_GEN_TAC `z:real` THEN DISCH_TAC THEN EXISTS_TAC `abs z` THEN
      ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
      TOPSPACE_EUCLIDEANREAL; CARTESIAN_PRODUCT_UNIV; IN_UNIV; REAL_SUB_0]]);;

(* The absolute value of a finite sum with one strictly dominant term        *)
let BEAL_GAUSS_GENERIC_ULTRA_SUM = prove
 (`!(k:A ring) v (D:T->bool) f t0.
        nonarchimedean_absolute_value k v /\ FINITE D /\ t0 IN D /\
        (!t. t IN D ==> f t IN ring_carrier k) /\
        (!t. t IN D /\ ~(t = t0) ==> v (f t) < v (f t0))
        ==> v (ring_sum k D f) = v (f t0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `ring_sum k D (f:T->A) =
    ring_add k (f t0) (ring_sum k (D DELETE t0) f)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `D = (t0:T) INSERT (D DELETE t0)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_DELETE; IN_DELETE];
    ALL_TAC] THEN
  ASM_CASES_TAC `D DELETE (t0:T) = {}` THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_ADD_RZERO]; ALL_TAC] THEN
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT; RING_SUM;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LT; FINITE_DELETE;
      ABSOLUTE_VALUE_POS]);;

(* Equal positive terms have equal logarithms *)
let BEAL_GAUSS_GENERIC_LOG_LEMMA = prove
 (`!x y p q. &0 <= p /\ &0 <= q /\ &0 < exp x * p /\ exp x * p = exp y * q
             ==> x + log p = y + log q`,
  ASM_SMT_TAC[REAL_EXP_POS_LT; LOG_MUL; LOG_EXP]);;

(* The ultrafilter of generic points, for the variables (:U); with           *)
(* BEAL_GAUSS_ORTHOGONAL_COMAP for every set of variables mapped             *)
(* injectively into them                                                     *)
let BEAL_GAUSS_ORTHOGONAL_EVAL = prove
 (`!(k:A ring) v (w:U->real).
        field k /\ nonarchimedean_absolute_value k v /\
        (!y e. &0 < e ==> ?x. ring_unit k x /\ abs (log (v x) - y) < e)
        ==> ?u:(U->A)net.
                lib_ultrafilter u /\
                eventually (\i. !j. ring_unit k (i j)) u /\
                beal_gauss_orthogonal k (:U) v u (\i. i) w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`product_topology (:U) (\j:U. euclideanreal)`;
                 `\(i:U->A) (j:U). log ((v:A->real) (i j))`;
                 `{i:U->A | !j. ring_unit k (i j)}`; `w:U->real`]
         BEAL_GAUSS_GENERIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_GAUSS_GENERIC_DENSE_UNITS; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF;
      TOPSPACE_EUCLIDEANREAL; CARTESIAN_PRODUCT_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:(U->A)net` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gen")))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `eventually
      (\i:U->A. !j. i j IN ring_carrier k /\ &0 < (v:A->real) (i j)) u`
  (LABEL_TAC "typ") THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; FIELD_UNIT; ABSOLUTE_VALUE_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:U. ((\i:U->A. log ((v:A->real) (i j))) ---> (w:U->real) j) u`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LIMIT_COMPONENTWISE; tendsto_real_def];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. monomial (:U) d
        ==> ((\i:U->A. (v:A->real) (beal_gauss_mon k d i)) --->
             exp (beal_gauss_wt d (w:U->real))) u`
  (LABEL_TAC "monlim") THENL
   [X_GEN_TAC `d:U->num` THEN DISCH_TAC THEN
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\i:U->A. exp (beal_gauss_wt (d:U->num) (\j. log ((v:A->real) (i
      j))))` THEN
    CONJ_TAC THENL
     [USE_THEN "typ" MP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SIMP_TAC[ISPECL [`k:A ring`; `(:U)`] BEAL_GAUSS_GENERIC_MON_LOG];
      MATCH_MP_TAC BEAL_GAUSS_GENERIC_LIM_EXP THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_LIMIT; BEAL_GAUSS_CONTINUOUS_WT; o_DEF;
        tendsto_real_def]];
    ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_orthogonal; IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO];
    X_GEN_TAC `j:U` THEN
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\i:U->A. exp (log ((v:A->real) (i (j:U))))` THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; EXP_LOG; BEAL_GAUSS_GENERIC_LIM_EXP];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `c < &0` THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; ABSOLUTE_VALUE_POS; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i:U->A. c < (v:A->real) (beal_gauss_mon k d i) * v (a (d:U->num))) u`
  (LABEL_TAC "big") THENL
   [MP_TAC(ISPECL
     [`u:(U->A)net`; `\i:U->A. (v:A->real) (beal_gauss_mon k (d:U->num) i)`;
      `\i:U->A. (v:A->real) (a (d:U->num))`;
      `exp (beal_gauss_wt (d:U->num) w)`; `(v:A->real) (a (d:U->num))`]
     REALLIM_MUL) THEN
    ASM_SIMP_TAC[REALLIM_CONST; tendsto_real] THEN
    DISCH_THEN(MP_TAC o SPEC
     `exp (beal_gauss_wt (d:U->num) w) * (v:A->real) (a d) - c`) THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i:U->A.
        !t. t IN D
            ==> !s. s IN D
                    ==> ~(t = s)
                        ==> ~(beal_gauss_wt t (\j. log ((v:A->real) (i j))) +
                              log (v ((a:(U->num)->A) t)) =
                              beal_gauss_wt s (\j. log (v (i j))) +
                              log (v (a s)))) u`
  (LABEL_TAC "sep") THENL
   [MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:U->num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_PRICE_LIMIT_FORALL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:U->num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `t:U->num = s` THEN
    ASM_REWRITE_TAC[EVENTUALLY_TRUE] THEN
    USE_THEN "gen" (MP_TAC o SPEC
     `{x:U->real | ~(beal_gauss_wt (t:U->num) x +
                     log ((v:A->real) ((a:(U->num)->A) t)) =
                     beal_gauss_wt s x + log (v (a s)))}`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BEAL_GAUSS_GENERIC_OPEN_NEQ] THEN
    MP_TAC(ISPECL
     [`(:U)`; `t:U->num`; `s:U->num`;
      `log ((v:A->real) ((a:(U->num)->A) t))`;
      `log ((v:A->real) ((a:(U->num)->A) s))`; `\j:U. j`]
     BEAL_GAUSS_DENSE_NEQ) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["typ"; "big"; "sep"] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:U->A` THEN REWRITE_TAC[] THEN INTRO_TAC "(sepi bigi) typi" THEN
  ABBREV_TAC
   `term = \t:U->num. ring_mul k (beal_gauss_mon k t (i:U->A)) (a t):A` THEN
  SUBGOAL_THEN
   `(!t. t IN D ==> (term:(U->num)->A) t IN ring_carrier k) /\
    (!t. t IN D
         ==> (v:A->real) (term t) =
             exp (beal_gauss_wt t (\j. log (v ((i:U->A) j)))) * v (a t))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "term" THEN
    ASM_SIMP_TAC[RING_MUL; BEAL_GAUSS_MON; ABSOLUTE_VALUE_MUL; ISPECL [`k:A ring`;
      `(:U)`] BEAL_GAUSS_GENERIC_MON_LOG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k D (\t:U->num. ring_mul k (beal_gauss_mon k t (i:U->A)) (a t)) =
    ring_sum k D (term:(U->num)->A)`
  SUBST1_TAC THENL [EXPAND_TAC "term" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`D:(U->num)->bool`;
                 `\t:U->num. SOME((v:A->real) ((term:(U->num)->A) t))`]
         RH_PRICE_SUM_EXISTS_MAX_LEMMA) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[RH_BOT_LE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:U->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `c < (v:A->real) ((term:(U->num)->A) d)` ASSUME_TAC THENL
   [REMOVE_THEN "bigi" MP_TAC THEN
    ASM_SIMP_TAC[ISPECL [`k:A ring`; `(:U)`] BEAL_GAUSS_GENERIC_MON_LOG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:A->real) (ring_sum k D (term:(U->num)->A)) = v (term (t0:U->num))`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  MATCH_MP_TAC BEAL_GAUSS_GENERIC_ULTRA_SUM THEN ASM_SMT_TAC[REAL_LT_LE;
    BEAL_GAUSS_GENERIC_LOG_LEMMA; ABSOLUTE_VALUE_POS]);;

type_invention_error := false;;
