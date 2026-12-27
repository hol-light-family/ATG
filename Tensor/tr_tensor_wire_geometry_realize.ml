(* ========================================================================= *)
(* Realization in geodesic metric spaces. Every finite seed metric of a      *)
(* family embeds into a Busemann convex geodesic metric space all of whose   *)
(* finite configurations belong to the family (a compactness argument over   *)
(* formal mixtures of points, then the metric quotient).                     *)
(*                                                                           *)
(*   tr_tensor_wire_geometry_local good X d   all finite samples of the      *)
(*                                            distance d on X are in the     *)
(*                                            family                         *)
(*   tr_tensor_wire_geometry_term_leaf, _term_mix                            *)
(*                                            the terms: a point, a mixture  *)
(*                                            of two terms                   *)
(*   tr_tensor_wire_geometry_height           the height of a term           *)
(*                                                                           *)
(* Main results: TR_TENSOR_WIRE_GEOMETRY_IS_PSEUDO_NONNEG, _LOCAL_LAWS,      *)
(* _LOCAL_BUSEMANN and _FAMILY_REALIZE.                                      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_wire_geometry_defs.ml and       *)
(* Tensor/tr_shared_spectral_books_sector.ml).                               *)
(* - A family is good:(I->bool)->(I->I->real)->bool on finite nonempty site  *)
(*   sets of one type I. tr_tensor_wire_geometry_local good X d is stated    *)
(*   for a distance d:B->B->real on a set X:B->bool of points: every sample  *)
(*   p:I->B of a finite nonempty t:I->bool into X gives good t (the pull of  *)
(*   d along p). The samples are indexed by finite sets of the family type   *)
(*   I, so the theorems that need samples of a given size                    *)
(*   (TR_TENSOR_WIRE_GEOMETRY_LOCAL_LAWS, _LOCAL_BUSEMANN, _FAMILY_REALIZE)  *)
(*   assume INFINITE (:I).                                                   *)
(* - A metric space is m:A metric of Multivariate/metric.ml (points in       *)
(*   mspace m, distance mdist m), as in                                      *)
(*   Tensor/tr_shared_spectral_books_sector.ml.                              *)
(*   TR_TENSOR_WIRE_GEOMETRY_FAMILY_REALIZE gives the metric space on the    *)
(*   type of terms (I)tr_tensor_wire_geometry_term (its points are a set of  *)
(*   representatives of the metric quotient) with the embedding f of the     *)
(*   seed set s.                                                             *)
(* - The terms (mix a b t with t in [0,1]) are the polymorphic recursive     *)
(*   type (A)tr_tensor_wire_geometry_term with a real parameter; the         *)
(*   constraint 0 <= t <= 1 is stated where used.                            *)
(* - Lemmas: TR_TENSOR_WIRE_GEOMETRY_LOCAL_CLOSED (the distances all of      *)
(*   whose finite samples are in the family form a closed set), _REQUEST_LT  *)
(*   (the parts of a mixture have smaller height), _SATISFY_FINITE and       *)
(*   _SATISFY_ALL (finitely many, then all mixtures a b t lie at the         *)
(*   fraction t between a and b, for a distance in the family, resp. for     *)
(*   one all of whose finite samples are in the family),                     *)
(*   _GEODESIC_OF_FRACTION (a Busemann convex metric space with points at    *)
(*   every fraction is geodesic).                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Multivariate/metric.ml";;
needs "Tensor/tr_tensor_wire_geometry_defs.ml";;
needs "Tensor/tr_shared_spectral_books_sector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pseudometrics.                                                            *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_WIRE_GEOMETRY_IS_PSEUDO_NONNEG = prove
 (`!(s:I->bool) d x y.
        tr_tensor_wire_geometry_is_pseudo s d /\ x IN s /\ y IN s
        ==> &0 <= d x y`,
  ASM_SMT_TAC[tr_tensor_wire_geometry_is_pseudo]);;

(* ------------------------------------------------------------------------- *)
(* Distances all of whose finite samples are in the family.                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_wire_geometry_local = new_definition
 `tr_tensor_wire_geometry_local (good:(I->bool)->(I->I->real)->bool)
                                (X:B->bool) (d:B->B->real) <=>
    !t (p:I->B). FINITE t /\ ~(t = {}) /\ (!x. x IN t ==> p x IN X)
                 ==> good t (tr_tensor_wire_geometry_distance_pull d p)`;;

let TR_TENSOR_WIRE_GEOMETRY_LOCAL_SAMPLE = prove
 (`!(good:(I->bool)->(I->I->real)->bool) (X:B->bool) d (bs:num->B) n.
        INFINITE(:I) /\ tr_tensor_wire_geometry_local good X d /\ ~(n = 0) /\
        (!k. k < n ==> bs k IN X)
        ==> ?t (q:num->I) (p:I->B).
              FINITE t /\ ~(t = {}) /\
              (!k. k < n ==> q k IN t /\ p (q k) = bs k) /\
              good t (tr_tensor_wire_geometry_distance_pull d p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INFINITE_CARD_LE]) THEN
  REWRITE_TAC[le_c; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:num->I`) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INJECTIVE_LEFT_INVERSE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:I->num`) THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (f:num->I) {k | k < n}`; `f:num->I`; `\i:I. (bs:num->B) (g i)`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; IMAGE_EQ_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
    EXISTS_TAC `0` THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[tr_tensor_wire_geometry_local]) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; IMAGE_EQ_EMPTY] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
      EXISTS_TAC `0` THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[FORALL_IN_IMAGE; IN_ELIM_THM]]]);;

let TR_TENSOR_WIRE_GEOMETRY_LOCAL_LAWS = prove
 (`!(good:(I->bool)->(I->I->real)->bool) (X:B->bool) d.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_local good X d
        ==> tr_tensor_wire_geometry_wire_laws X d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!bs:num->B. (!k. k < 8 ==> bs k IN X)
                ==> ?t (q:num->I) (p:I->B).
                      (!k. k < 8 ==> q k IN t /\ p (q k) = bs k) /\
                      tr_tensor_wire_geometry_wire_laws t
                        (tr_tensor_wire_geometry_distance_pull d p)`
  (LABEL_TAC "S") THENL
   [ASM_SMT_TAC[tr_tensor_wire_geometry_family; TR_TENSOR_WIRE_GEOMETRY_LOCAL_SAMPLE]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo;
              tr_tensor_wire_geometry_between] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC `\k:num. (x:B)`);
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC `\k:num. if k = 0 then (x:B) else y`);
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC
      `\k:num. if k = 0 then (x:B) else if k = 1 then y else z`);
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC
      `\k:num. if k = 0 then (a:B) else if k = 1 then b else if k = 2 then z
               else if k = 3 then a' else if k = 4 then b' else z'`);
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC
      `\k:num. if k = 0 then (x:B) else if k = 1 then y else if k = 2 then z
               else if k = 3 then w else if k = 4 then p else if k = 5 then p'
               else if k = 6 then n else n'`)] THEN
  (ANTS_TAC THENL
    [ASM_SMT_TAC[];
     ALL_TAC]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; tr_tensor_wire_geometry_wire_laws;
              tr_tensor_wire_geometry_is_pseudo; tr_tensor_wire_geometry_distance_pull;
              tr_tensor_wire_geometry_between] THEN
  MAP_EVERY X_GEN_TAC [`ss:I->bool`; `qq:num->I`; `pp:I->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THENL
   [DISCH_THEN(MP_TAC o SPEC `(qq:num->I) 0` o CONJUNCT1 o CONJUNCT1);
    DISCH_THEN(MP_TAC o SPECL [`(qq:num->I) 0`; `(qq:num->I) 1`] o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT1);
    DISCH_THEN(MP_TAC o SPECL [`(qq:num->I) 0`; `(qq:num->I) 1`; `(qq:num->I) 2`] o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT1);
    DISCH_THEN(MP_TAC o SPECL
     [`(qq:num->I) 0`; `(qq:num->I) 1`; `(qq:num->I) 2`; `(qq:num->I) 3`;
      `(qq:num->I) 4`; `(qq:num->I) 5`; `t:real`] o CONJUNCT1 o CONJUNCT2);
    DISCH_THEN(MP_TAC o SPECL
     [`(qq:num->I) 0`; `(qq:num->I) 1`; `(qq:num->I) 2`; `(qq:num->I) 3`; `t:real`;
      `u:real`; `e:real`; `(qq:num->I) 4`; `(qq:num->I) 5`; `(qq:num->I) 6`;
      `(qq:num->I) 7`] o CONJUNCT2 o CONJUNCT2)] THEN
  ASM_SIMP_TAC[ARITH]);;

let TR_TENSOR_WIRE_GEOMETRY_LOCAL_BUSEMANN = prove
 (`!(good:(I->bool)->(I->I->real)->bool) (m:B metric).
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        tr_tensor_wire_geometry_local good (mspace m) (\x y. mdist m (x,y))
        ==> tr_shared_spectral_books_sector_busemann m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_WIRE_GEOMETRY_LOCAL_LAWS) THEN
  ASM_SIMP_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_between;
    tr_shared_spectral_books_sector_busemann; tr_shared_spectral_books_sector_fraction;
    IN_REAL_INTERVAL]);;

let TR_TENSOR_WIRE_GEOMETRY_TOPSPACE_DISTANCE = prove
 (`!d:B->B->real.
        d IN topspace (product_topology (:B)
                         (\x. product_topology (:B) (\y. euclideanreal)))`,
  ASM_SMT_TAC[TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM; TOPSPACE_EUCLIDEANREAL;
    EXTENSIONAL_UNIV]);;

let TR_TENSOR_WIRE_GEOMETRY_CONTINUOUS_COORD = prove
 (`!a b:B.
        continuous_map
          (product_topology (:B) (\x. product_topology (:B) (\y. euclideanreal)),
           euclideanreal)
          (\e. e a b)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\e:B->B->real. e a b) = (\e. e b) o (\e. e a)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let TR_TENSOR_WIRE_GEOMETRY_LOCAL_CLOSED = prove
 (`!good:(I->bool)->(I->I->real)->bool.
        tr_tensor_wire_geometry_family good
        ==> closed_in
              (product_topology (:B) (\x. product_topology (:B)
                                            (\y. euclideanreal)))
              {d | tr_tensor_wire_geometry_local good (:B) d}`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{d | tr_tensor_wire_geometry_local good (:B) d} =
    INTERS {{d:B->B->real | good t (tr_tensor_wire_geometry_distance_pull d p)} |
            t,p | FINITE t /\ ~(t = {}) /\ !x:I. x IN t ==> (p x:B) IN (:B)}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[EXTENSION; IN_INTERS; IN_ELIM_THM; FORALL_IN_GSPEC; tr_tensor_wire_geometry_local];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTERS THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    ASM_SMT_TAC[FINITE_SING];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `Fm = \d:B->B->real. RESTRICTION ((t:I->bool) CROSS t)
          (\q:I#I. d ((p:I->B) (FST q)) (p (SND q)))` THEN
  SUBGOAL_THEN
   `{d:B->B->real | good t (tr_tensor_wire_geometry_distance_pull d p)} =
    {d | d IN topspace (product_topology (:B)
                          (\x. product_topology (:B) (\y. euclideanreal))) /\
         Fm d IN {d | EXTENSIONAL ((t:I->bool) CROSS t) d /\
                     good t (\x y. d(x,y))}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[TR_TENSOR_WIRE_GEOMETRY_TOPSPACE_DISTANCE; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `d:B->B->real` THEN EXPAND_TAC "Fm" THEN
    ASM_SMT_TAC[IN; RESTRICTION_IN_EXTENSIONAL; tr_tensor_wire_geometry_family; RESTRICTION;
      IN_CROSS; tr_tensor_wire_geometry_distance_pull];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `product_topology ((t:I->bool) CROSS t) (\p:I#I. euclideanreal)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_COMPONENTWISE; TR_TENSOR_WIRE_GEOMETRY_FAMILY_CLOSED_IN] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "Fm" THEN ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`x:I`; `y:I`] THEN STRIP_TAC THEN
  EXPAND_TAC "Fm" THEN ASM_SIMP_TAC[RESTRICTION; IN_CROSS;
    TR_TENSOR_WIRE_GEOMETRY_CONTINUOUS_COORD]);;

(* ------------------------------------------------------------------------- *)
(* Formal mixtures of points.                                                *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_WIRE_GEOMETRY_TERM_INDUCT,TR_TENSOR_WIRE_GEOMETRY_TERM_RECURSION =
  define_type
   "tr_tensor_wire_geometry_term =
      tr_tensor_wire_geometry_term_leaf A
    | tr_tensor_wire_geometry_term_mix tr_tensor_wire_geometry_term
                                       tr_tensor_wire_geometry_term real";;

let tr_tensor_wire_geometry_height = define
 `(tr_tensor_wire_geometry_height (tr_tensor_wire_geometry_term_leaf (i:A)) = 0) /\
  (tr_tensor_wire_geometry_height
     (tr_tensor_wire_geometry_term_mix (a:(A)tr_tensor_wire_geometry_term) b t) =
     MAX (tr_tensor_wire_geometry_height a)
         (tr_tensor_wire_geometry_height b) + 1)`;;

let TR_TENSOR_WIRE_GEOMETRY_REQUEST_LT = prove
 (`!(a:(A)tr_tensor_wire_geometry_term) b t.
        tr_tensor_wire_geometry_height a <
        tr_tensor_wire_geometry_height (tr_tensor_wire_geometry_term_mix a b t) /\
        tr_tensor_wire_geometry_height b <
        tr_tensor_wire_geometry_height (tr_tensor_wire_geometry_term_mix a b t)`,
  REWRITE_TAC[tr_tensor_wire_geometry_height] THEN ARITH_TAC);;

let TR_TENSOR_WIRE_GEOMETRY_BETWEEN_PULL = prove
 (`!(e:J->J->real) (g:I->J) a b c t.
        tr_tensor_wire_geometry_between (tr_tensor_wire_geometry_distance_pull e g)
          a b c t <=>
        tr_tensor_wire_geometry_between e (g a) (g b) (g c) t`,
  REWRITE_TAC[tr_tensor_wire_geometry_between; tr_tensor_wire_geometry_distance_pull]);;

(* The type of a term of the wire geometry over indices of type I.           *)
new_type_abbrev("wire_term",`:I tr_tensor_wire_geometry_term`);;

let TR_TENSOR_WIRE_GEOMETRY_SATISFY_FINITE = prove
 (`!(good:(I->bool)->(I->I->real)->bool) s d M.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        FINITE s /\ ~(s = {}) /\ good s d /\
        (!x y. x IN s /\ y IN s ==> d x y <= M)
        ==> !V. FINITE V /\ (!a b t. (a,b,t) IN V ==> &0 <= t /\ t <= &1)
                ==> ?J (e:I->I->real) (f:wire_term->I).
                      FINITE J /\ ~(J = {}) /\ good J e /\
                      (!x y. x IN J /\ y IN J ==> e x y <= M) /\
                      (!u. f u IN J) /\
                      (!x y. x IN s /\ y IN s
                             ==> e (f (tr_tensor_wire_geometry_term_leaf x))
                                   (f (tr_tensor_wire_geometry_term_leaf y)) =
                                 d x y) /\
                      (!a b t. (a,b,t) IN V
                               ==> tr_tensor_wire_geometry_between
                                     (tr_tensor_wire_geometry_distance_pull e f)
                                     a b (tr_tensor_wire_geometry_term_mix a b t) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_wire_geometry_family]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fext") (CONJUNCTS_THEN2 (LABEL_TAC "fclosed")
    (CONJUNCTS_THEN2 (LABEL_TAC "fpull") (CONJUNCTS_THEN2 (LABEL_TAC "fscale")
    (CONJUNCTS_THEN2 (LABEL_TAC "fins") (LABEL_TAC "flaws")))))) THEN
  X_CHOOSE_TAC `s0:I` (REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]
    (ASSUME `~(s:I->bool = {})`)) THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(!n V. FINITE V /\ CARD V = n /\ Q V ==> R V)
    ==> (!V:X->bool. FINITE V /\ Q V ==> R V)`) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "IH") THEN
  X_GEN_TAC `V:(wire_term#wire_term#real)->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `V:(wire_term#wire_term#real)->bool = {}` THENL
  [MP_TAC(ISPECL
    [`\i:I. if i IN s then i else s0`;
     `\(t:real) (a:wire_term) (b:wire_term) (fa:I) (fb:I). (s0:I)`]
    TR_TENSOR_WIRE_GEOMETRY_TERM_RECURSION) THEN
   DISCH_THEN(X_CHOOSE_THEN `f:wire_term->I` STRIP_ASSUME_TAC) THEN
   MAP_EVERY EXISTS_TAC [`s:I->bool`; `d:I->I->real`; `f:wire_term->I`] THEN
   ASM_SIMP_TAC[NOT_IN_EMPTY] THEN
   ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_TERM_INDUCT];
   SUBGOAL_THEN
   `?a0 b0 t0. (a0,b0,t0) IN (V:(wire_term#wire_term#real)->bool) /\
               !a b t. (a,b,t) IN V
                       ==> tr_tensor_wire_geometry_height
                             (tr_tensor_wire_geometry_term_mix a b t) <=
                           tr_tensor_wire_geometry_height
                             (tr_tensor_wire_geometry_term_mix a0 b0 (t0:real))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `IMAGE (\v:wire_term#wire_term#real.
          &(tr_tensor_wire_geometry_height
              (tr_tensor_wire_geometry_term_mix (FST v) (FST(SND v)) (SND(SND v))))) V`
     SUP_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE;
                 EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
   SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_0]; ALL_TAC] THEN
  USE_THEN "IH" (MP_TAC o SPEC `CARD(V DELETE (a0:wire_term,b0:wire_term,t0:real))`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARD_DELETE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `V DELETE (a0:wire_term,b0:wire_term,t0:real)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?z:I. ~(z IN J)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(:I)`; `J:I->bool`] INFINITE_DIFF_FINITE) THEN
    ASM_SMT_TAC[INFINITE_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t0 /\ t0 <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "fins" (MP_TAC o SPECL [`J:I->bool`; `e:I->I->real`;
    `(f:wire_term->I) a0`; `(f:wire_term->I) b0`; `t0:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:I`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':I->I->real` STRIP_ASSUME_TAC) THEN
  USE_THEN "flaws" (MP_TAC o SPECL [`(z:I) INSERT J`; `e':I->I->real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_wire_geometry_wire_laws; tr_tensor_wire_geometry_is_pseudo] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "eself") (CONJUNCTS_THEN2 (LABEL_TAC "esym") (K ALL_TAC)))
    (CONJUNCTS_THEN2 (LABEL_TAC "econv") (K ALL_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`(z:I) INSERT J`; `e':I->I->real`;
    `\u. if u = tr_tensor_wire_geometry_term_mix a0 b0 t0 then z else (f:wire_term->I) u`] THEN
  ASM_REWRITE_TAC[FINITE_INSERT; NOT_INSERT_EMPTY] THEN
   REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `!y. y IN J ==> (e':I->I->real) z y <= M` ASSUME_TAC THENL
     [X_GEN_TAC `y:I` THEN DISCH_TAC THEN
      USE_THEN "econv" (MP_TAC o SPECL [`(f:wire_term->I) a0`; `(f:wire_term->I) b0`; `z:I`;
        `y:I`; `y:I`; `y:I`; `t0:real`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_INSERT; tr_tensor_wire_geometry_between] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(&1 - t0) * (e':I->I->real) ((f:wire_term->I) a0) y <= (&1 - t0) * M /\
        t0 * e' (f b0) y <= t0 * M`
      MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL];
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    ASM_SIMP_TAC[distinctness "tr_tensor_wire_geometry_term"];
    ALL_TAC] THEN
   REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TR_TENSOR_WIRE_GEOMETRY_BETWEEN_PULL] THEN
  ASM_CASES_TAC `(a:wire_term,b:wire_term,t:real) = (a0,b0,t0)` THENL
   [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_REQUEST_LT]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:wire_term`; `b:wire_term`; `t:real`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun u -> u = `tr_tensor_wire_geometry_distance_pull:(I->I->real)->(wire_term->I)->wire_term->wire_term->real`)) (concl th))) THEN
  ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_BETWEEN_PULL; tr_tensor_wire_geometry_between;
    TR_TENSOR_WIRE_GEOMETRY_REQUEST_LT]]);;

let TR_TENSOR_WIRE_GEOMETRY_CLOSED_BETWEEN = prove
 (`!(a:B) b z t.
        closed_in
          (product_topology (:B) (\x. product_topology (:B) (\y. euclideanreal)))
          {e | tr_tensor_wire_geometry_between e a b z t}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{e:B->B->real | tr_tensor_wire_geometry_between e a b z t} =
    {e | e IN topspace (product_topology (:B)
                          (\x. product_topology (:B) (\y. euclideanreal))) /\
         (\e. e a z) e = (\e. t * e a b) e} INTER
    {e | e IN topspace (product_topology (:B)
                          (\x. product_topology (:B) (\y. euclideanreal))) /\
         (\e. e z b) e = (\e. (&1 - t) * e a b) e}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; tr_tensor_wire_geometry_between;
                TR_TENSOR_WIRE_GEOMETRY_TOPSPACE_DISTANCE];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAPS_EQ THEN
  EXISTS_TAC `euclideanreal` THEN
  ASM_SIMP_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL; TR_TENSOR_WIRE_GEOMETRY_CONTINUOUS_COORD;
    CONTINUOUS_MAP_REAL_LMUL]);;

let TR_TENSOR_WIRE_GEOMETRY_SATISFY_ALL = prove
 (`!(good:(I->bool)->(I->I->real)->bool) s d.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        FINITE s /\ ~(s = {}) /\ good s d
        ==> ?e:wire_term->wire_term->real.
              tr_tensor_wire_geometry_local good (:wire_term) e /\
              (!x y. x IN s /\ y IN s
                     ==> e (tr_tensor_wire_geometry_term_leaf x)
                           (tr_tensor_wire_geometry_term_leaf y) = d x y) /\
              (!a b t. &0 <= t /\ t <= &1
                       ==> tr_tensor_wire_geometry_between e a b
                             (tr_tensor_wire_geometry_term_mix a b t) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\p:I#I. (d:I->I->real) (FST p) (SND p)`; `(s:I->bool) CROSS s`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FORALL_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  ABBREV_TAC `X = product_topology (:wire_term)
                    (\x. product_topology (:wire_term) (\y. euclideanreal))` THEN
  ABBREV_TAC `K = cartesian_product (:wire_term)
                    (\x. cartesian_product (:wire_term) (\y. real_interval[&0,M]))` THEN
  SUBGOAL_THEN `compact_in X (K:(wire_term->wire_term->real)->bool)` MP_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL]; ALL_TAC] THEN
  REWRITE_TAC[COMPACT_IN_FIP] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `C = {e | tr_tensor_wire_geometry_local (good:(I->bool)->(I->I->real)->bool)
               (:wire_term) e} INTER
         INTERS {{e | e IN topspace X /\
                      e (tr_tensor_wire_geometry_term_leaf x)
                        (tr_tensor_wire_geometry_term_leaf y) = (d:I->I->real) x y} |
                 x,y | x IN s /\ y IN s}` THEN
  ABBREV_TAC
   `R = \v:wire_term#wire_term#real. {e:wire_term->wire_term->real |
          tr_tensor_wire_geometry_between e (FST v) (FST(SND v))
            (tr_tensor_wire_geometry_term_mix (FST v) (FST(SND v)) (SND(SND v)))
            (SND(SND v))}` THEN
  DISCH_THEN(MP_TAC o SPEC
   `(C:(wire_term->wire_term->real)->bool) INSERT
    IMAGE (R:wire_term#wire_term#real->(wire_term->wire_term->real)->bool)
          {v | &0 <= SND(SND v) /\ SND(SND v) <= &1}`) THEN
  ANTS_TAC THENL
  [CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [EXPAND_TAC "C" THEN
    MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_LOCAL_CLOSED];
      MATCH_MP_TAC CLOSED_IN_INTERS THEN CONJ_TAC THENL
       [ASM_SMT_TAC[MEMBER_NOT_EMPTY];
        REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAPS_EQ THEN EXISTS_TAC `euclideanreal` THEN
        EXPAND_TAC "X" THEN
        REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEANREAL; TR_TENSOR_WIRE_GEOMETRY_CONTINUOUS_COORD;
                    CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV]]];
    X_GEN_TAC `v:wire_term#wire_term#real` THEN DISCH_TAC THEN
    EXPAND_TAC "R" THEN EXPAND_TAC "X" THEN
    REWRITE_TAC[TR_TENSOR_WIRE_GEOMETRY_CLOSED_BETWEEN]];
    X_GEN_TAC `G:((wire_term->wire_term->real)->bool)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?V. FINITE V /\ V SUBSET {v:wire_term#wire_term#real | &0 <= SND(SND v) /\ SND(SND v) <= &1} /\
        (G:((wire_term->wire_term->real)->bool)->bool) DELETE C = IMAGE R V` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM FINITE_SUBSET_IMAGE; FINITE_DELETE] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_WIRE_GEOMETRY_SATISFY_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `V:wire_term#wire_term#real->bool`)] THEN
  ANTS_TAC THENL
   [ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`J:I->bool`; `e0:I->I->real`; `f:wire_term->I`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_INTERS] THEN
  EXISTS_TAC `tr_tensor_wire_geometry_distance_pull (e0:I->I->real) (f:wire_term->I)` THEN
  CONJ_TAC THENL
    [EXPAND_TAC "K" THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_UNIV; EXTENSIONAL_UNIV;
              tr_tensor_wire_geometry_distance_pull; IN_REAL_INTERVAL] THEN
  MAP_EVERY X_GEN_TAC [`x:wire_term`; `y:wire_term`] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_IS_PSEUDO_NONNEG THEN
  EXISTS_TAC `J:I->bool` THEN ASM_SMT_TAC[tr_tensor_wire_geometry_family;
    tr_tensor_wire_geometry_wire_laws];
     X_GEN_TAC `c:(wire_term->wire_term->real)->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `c:(wire_term->wire_term->real)->bool = C` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN MAP_EVERY EXPAND_TAC ["C"; "X"] THEN
    REWRITE_TAC[IN_INTER; IN_INTERS; FORALL_IN_GSPEC; IN_ELIM_THM;
                TR_TENSOR_WIRE_GEOMETRY_TOPSPACE_DISTANCE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_wire_geometry_local; IN_UNIV] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`t:I->bool`; `J:I->bool`; `e0:I->I->real`;
                                  `\x:I. (f:wire_term->I) (p x)`] o
        CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [tr_tensor_wire_geometry_family]) THEN
      ASM_REWRITE_TAC[tr_tensor_wire_geometry_distance_pull];
      ASM_REWRITE_TAC[tr_tensor_wire_geometry_distance_pull]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:(wire_term->wire_term->real)->bool) IN IMAGE R (V:wire_term#wire_term#real->bool)` MP_TAC THENL
   [ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:wire_term#wire_term#real` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  EXPAND_TAC "R" THEN ASM_SMT_TAC[]]];
   MAP_EVERY EXPAND_TAC ["C"; "R"] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_INTERS; FORALL_IN_INSERT;
              FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(wire_term->wire_term->real)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:(wire_term->wire_term->real)` THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a:wire_term,b:wire_term,t:real)`) THEN
  ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Passing to a metric space.                                                *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_WIRE_GEOMETRY_GEODESIC_OF_FRACTION = prove
 (`!m:A metric.
        tr_shared_spectral_books_sector_busemann m /\
        (!x y t. x IN mspace m /\ y IN mspace m /\ &0 <= t /\ t <= &1
                 ==> ?z. tr_shared_spectral_books_sector_fraction m x y z t)
        ==> tr_shared_spectral_books_is_geodesic m`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frac")) THEN
  REWRITE_TAC[tr_shared_spectral_books_is_geodesic] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?g:real->A. !t. &0 <= t /\ t <= &1
                    ==> tr_shared_spectral_books_sector_fraction m x y (g t) t`
  (X_CHOOSE_THEN `g:real->A` (LABEL_TAC "g")) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `g:real->A` THEN
  REWRITE_TAC[tr_shared_spectral_books_is_segment; IN_REAL_INTERVAL] THEN
  REMOVE_THEN "g" (LABEL_TAC "g" o REWRITE_RULE[tr_shared_spectral_books_sector_fraction]) THEN
  SUBGOAL_THEN `!t. &0 <= t /\ t <= &1 ==> (g:real->A) t IN mspace m` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MDIST_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[MDIST_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. &0 <= s /\ s <= &1 /\ &0 <= t /\ t <= &1 /\ s < t
          ==> mdist m ((g:real->A) s,g t) = (t - s) * mdist m (x,y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "g" (MP_TAC o SPEC `t:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "frac" (MP_TAC o SPECL [`x:A`; `(g:real->A) t`; `s / t`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
    REWRITE_TAC[tr_shared_spectral_books_sector_fraction] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "z1") (LABEL_TAC "z2")))))) THEN
    REMOVE_THEN "z1" (fun th1 -> REMOVE_THEN "z2" (fun th2 ->
      SUBGOAL_THEN `mdist m (x:A,z) = s * mdist m (x,y) /\
                    mdist m (z,(g:real->A) t) = (t - s) * mdist m (x,y)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[th1; th2] THEN
        UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
        ALL_TAC])) THEN
    SUBGOAL_THEN `(g:real->A) s = z` (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_SECTOR_BUSEMANN_FRACTION_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`m:A metric`; `x:A`; `y:A`; `s:real`] THEN
    USE_THEN "g" (MP_TAC o SPEC `s:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL; tr_shared_spectral_books_sector_fraction] THEN
    MP_TAC(ISPECL [`m:A metric`; `z:A`; `(g:real->A) t`; `y:A`] MDIST_TRIANGLE) THEN
    MP_TAC(ISPECL [`m:A metric`; `x:A`; `z:A`; `y:A`] MDIST_TRIANGLE) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (REAL_ARITH `s < t \/ s = t \/ t < s`) THENL
   [ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[MDIST_REFL] THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`m:A metric`; `(g:real->A) s`; `(g:real->A) t`] MDIST_SYM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC]);;

let TR_TENSOR_WIRE_GEOMETRY_PSEUDO_REP = prove
 (`!e:B->B->real.
        tr_tensor_wire_geometry_is_pseudo (:B) e
        ==> (!v. e (@u. e u v = &0) v = &0) /\
            (!a b. e (@u. e u a = &0) (@u. e u b = &0) = e a b) /\
            (!a b. e a b = &0 ==> (@u. e u a = &0) = (@u. e u b = &0))`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_wire_geometry_is_pseudo; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "refl")
    (CONJUNCTS_THEN2 (LABEL_TAC "sym") (LABEL_TAC "tri"))) THEN
  SUBGOAL_THEN `!v:B. (e:B->B->real) (@u. e u v = &0) v = &0` (LABEL_TAC "sel") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sel" (fun th -> REWRITE_TAC[th]);
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[]]);;

let TR_TENSOR_WIRE_GEOMETRY_FAMILY_REALIZE = prove
 (`!(good:(I->bool)->(I->I->real)->bool) s d.
        INFINITE(:I) /\ tr_tensor_wire_geometry_family good /\
        FINITE s /\ ~(s = {}) /\ good s d
        ==> ?(m:wire_term metric) f.
              tr_tensor_wire_geometry_local good (mspace m) (\x y. mdist m (x,y)) /\
              (!x. x IN s ==> f x IN mspace m) /\
              (!x y. x IN s /\ y IN s ==> mdist m (f x,f y) = d x y) /\
              tr_shared_spectral_books_is_geodesic m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_WIRE_GEOMETRY_SATISFY_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(wire_term->wire_term->real)` (CONJUNCTS_THEN2 (LABEL_TAC "loc")
    (CONJUNCTS_THEN2 (LABEL_TAC "leaf") (LABEL_TAC "mix")))) THEN
  SUBGOAL_THEN `tr_tensor_wire_geometry_wire_laws (:wire_term) (e:(wire_term->wire_term->real))`
  (LABEL_TAC "laws") THENL
   [ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOCAL_LAWS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep:wire_term->wire_term.
        (!v. (e:(wire_term->wire_term->real)) (rep v) v = &0) /\
        (!a b. e (rep a) (rep b) = e a b) /\
        (!a b. e a b = &0 ==> rep a = rep b)` (X_CHOOSE_THEN `rep:wire_term->wire_term`
    (CONJUNCTS_THEN2 (LABEL_TAC "r1") (CONJUNCTS_THEN2 (LABEL_TAC "r2") (LABEL_TAC "r3"))))
  THENL
   [EXISTS_TAC `\v:wire_term. @u. (e:(wire_term->wire_term->real)) u v = &0` THEN
    ASM_SMT_TAC[TR_TENSOR_WIRE_GEOMETRY_PSEUDO_REP; tr_tensor_wire_geometry_wire_laws];
    ALL_TAC] THEN
  USE_THEN "laws" (MP_TAC o CONJUNCT1 o REWRITE_RULE[tr_tensor_wire_geometry_wire_laws]) THEN
  REWRITE_TAC[tr_tensor_wire_geometry_is_pseudo; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "refl")
    (CONJUNCTS_THEN2 (LABEL_TAC "sym") (LABEL_TAC "tri"))) THEN
  SUBGOAL_THEN `!x. x IN IMAGE (rep:wire_term->wire_term) (:wire_term) ==> rep x = x`
  (LABEL_TAC "fix") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_metric_space (IMAGE (rep:wire_term->wire_term) (:wire_term),
                     \p. (e:(wire_term->wire_term->real)) (FST p) (SND p))` MP_TAC THENL
   [REWRITE_TAC[is_metric_space] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      USE_THEN "sym" (fun th -> MESON_TAC[th]);
      USE_THEN "tri" (fun th -> MESON_TAC[th])];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP METRIC) THEN
  ABBREV_TAC `m = metric (IMAGE (rep:wire_term->wire_term) (:wire_term),
                          \p. (e:(wire_term->wire_term->real)) (FST p) (SND p))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "msp") (LABEL_TAC "mdi")) THEN
  SUBGOAL_THEN `!x y. mdist m (x:wire_term,y) = (e:(wire_term->wire_term->real)) x y`
  (LABEL_TAC "md") THENL
   [USE_THEN "mdi" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_wire_geometry_local (good:(I->bool)->(I->I->real)->bool)
      (mspace m) (\x y. mdist m (x:wire_term,y))` (LABEL_TAC "locm") THENL
   [USE_THEN "md" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SMT_TAC[tr_tensor_wire_geometry_local];
    ALL_TAC] THEN
  EXISTS_TAC `m:wire_term metric` THEN
  EXISTS_TAC `\x:I. (rep:wire_term->wire_term) (tr_tensor_wire_geometry_term_leaf x)` THEN
  USE_THEN "locm" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "msp" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "md" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "r2" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    USE_THEN "leaf" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_WIRE_GEOMETRY_GEODESIC_OF_FRACTION THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_WIRE_GEOMETRY_LOCAL_BUSEMANN]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `(rep:wire_term->wire_term) (tr_tensor_wire_geometry_term_mix x y t)` THEN
  ASM_SMT_TAC[tr_shared_spectral_books_sector_fraction; IN_IMAGE;
    tr_tensor_wire_geometry_between]);;
