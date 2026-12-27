(* ========================================================================= *)
(* The greatest subadditive minorant (vanishing at zero) of a nonnegative    *)
(* function on a commutative monoid: the infimum of the prices of all finite *)
(* decompositions (rh_envelope_hull; RH_ENVELOPE_HULL_LE, _HULL_ZERO,        *)
(* _HULL_ADD_LE).                                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The commutative monoid is a carrier G:A->bool with a zero z and an     *)
(*    addition op, passed as one tuple (G,z,op) as in                        *)
(*    Tensor/tr_tensor_tropical_separation.ml; rh_envelope_monoid (G,z,op)   *)
(*    says that G contains z and is closed under op, and that op is          *)
(*    commutative, associative with unit z on G. Functions on A matter on G  *)
(*    only.                                                                  *)
(*  - Finite sums in the monoid are rh_envelope_sum (G,z,op) s y: the        *)
(*    iterate of the extension of op by the identity off G (the              *)
(*    construction of ring_sum), over the i in s with y i in G.              *)
(*  - An additive map e between two such monoids maps G into G2 and          *)
(*    preserves z and op on G.                                               *)
(*  - The decompositions are indexed by the finite sets s of natural         *)
(*    numbers, with families y:num->A taking values in G on s (every finite  *)
(*    set is in bijection with such a set):                                  *)
(*      rh_envelope_offers (G,z,op) f x = the reals sum s (f o y) for the    *)
(*                         finite s:num->bool and y in G on s summing to x   *)
(*      rh_envelope_hull (G,z,op) f x   = inf of these offers                *)
(*  - That the hull is the greatest lower bound of the offers is stated as   *)
(*    the two inequalities (RH_ENVELOPE_HULL_GLB).                           *)
(*  - The hypothesis that f is nonnegative is explicit (on G), and the       *)
(*    points x are in G.                                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 25 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Commutative monoids on a carrier and their finite sums.                   *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_monoid = new_definition
 `rh_envelope_monoid (G:A->bool,z:A,op:A->A->A) <=>
        z IN G /\
        (!x y. x IN G /\ y IN G ==> op x y IN G) /\
        (!x y. x IN G /\ y IN G ==> op x y = op y x) /\
        (!x y w. x IN G /\ y IN G /\ w IN G
                 ==> op x (op y w) = op (op x y) w) /\
        (!x. x IN G ==> op z x = x)`;;

let rh_envelope_sum = new_definition
 `rh_envelope_sum (G:A->bool,z:A,op:A->A->A) (s:K->bool) (y:K->A) =
        iterate (\a b. if a IN G /\ b IN G then op a b
                       else if a IN G then b
                       else if b IN G then a
                       else @c. ~(c IN G))
                {i | i IN s /\ y i IN G} y`;;

(* ------------------------------------------------------------------------- *)
(* Offers and the hull.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_offers = new_definition
 `rh_envelope_offers (G:A->bool,z:A,op:A->A->A) (f:A->real) (x:A) =
        {r | ?s (y:num->A). FINITE s /\ (!i. i IN s ==> y i IN G) /\
                            rh_envelope_sum (G,z,op) s y = x /\
                            r = sum s (\i. f (y i))}`;;

let rh_envelope_hull = new_definition
 `rh_envelope_hull (G:A->bool,z:A,op:A->A->A) (f:A->real) (x:A) =
        inf (rh_envelope_offers (G,z,op) f x)`;;

let RH_ENVELOPE_NEUTRAL_EXT = prove
 (`!G e0 (op:A->A->A).
        rh_envelope_monoid (G,e0,op)
        ==> neutral (\a b. if a IN G /\ b IN G then op a b
                           else if a IN G then b
                           else if b IN G then a
                           else @c. ~(c IN G)) = e0`,
  ASM_SMT_TAC[rh_envelope_monoid; neutral]);;

let RH_ENVELOPE_MONOIDAL_EXT = prove
 (`!G e0 (op:A->A->A).
        rh_envelope_monoid (G,e0,op)
        ==> monoidal (\a b. if a IN G /\ b IN G then op a b
                            else if a IN G then b
                            else if b IN G then a
                            else @c. ~(c IN G))`,
  ASM_SMT_TAC[monoidal; RH_ENVELOPE_NEUTRAL_EXT; rh_envelope_monoid]);;

let RH_ENVELOPE_SUM_IN = prove
 (`!G e0 (op:A->A->A) (s:K->bool) y.
        rh_envelope_monoid (G,e0,op) ==> rh_envelope_sum (G,e0,op) s y IN G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_envelope_sum] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_ENVELOPE_MONOIDAL_EXT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    (INST_TYPE [`:K`,`:A`; `:A`,`:B`] ITERATE_CLOSED)) THEN
  DISCH_THEN(MP_TAC o BETA_RULE o SPEC `\x:A. x IN G`) THEN
  ASM_SMT_TAC[RH_ENVELOPE_NEUTRAL_EXT; rh_envelope_monoid]);;

let RH_ENVELOPE_SUM_CLAUSES = prove
 (`!G e0 (op:A->A->A).
        rh_envelope_monoid (G,e0,op)
        ==> (!y. rh_envelope_sum (G,e0,op) {} (y:K->A) = e0) /\
            (!i s (y:K->A).
                FINITE s /\ ~(i IN s) /\ y i IN G
                ==> rh_envelope_sum (G,e0,op) (i INSERT s) y =
                    op (y i) (rh_envelope_sum (G,e0,op) s y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ENVELOPE_MONOIDAL_EXT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ENVELOPE_NEUTRAL_EXT) THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP
    (INST_TYPE [`:K`,`:A`; `:K`,`:B`; `:A`,`:C`] ITERATE_CLAUSES) th)) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_envelope_sum; NOT_IN_EMPTY; EMPTY_GSPEC]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ENVELOPE_SUM_IN) THEN
  ASM_REWRITE_TAC[rh_envelope_sum] THEN
  SUBGOAL_THEN `{j:K | j IN i INSERT s /\ (y:K->A) j IN G} =
                i INSERT {j | j IN s /\ y j IN G}` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM]);;

let RH_ENVELOPE_SUM_SING = prove
 (`!G e0 (op:A->A->A) (i:K) y.
        rh_envelope_monoid (G,e0,op) /\ y i IN G
        ==> rh_envelope_sum (G,e0,op) {i} y = y i`,
  ASM_SMT_TAC[RH_ENVELOPE_SUM_CLAUSES; FINITE_EMPTY; rh_envelope_monoid]);;

let RH_ENVELOPE_SUM_UNION = prove
 (`!G e0 (op:A->A->A) (s:K->bool) t y.
        rh_envelope_monoid (G,e0,op) /\
        FINITE s /\ FINITE t /\ DISJOINT s t
        ==> rh_envelope_sum (G,e0,op) (s UNION t) y =
            op (rh_envelope_sum (G,e0,op) s y) (rh_envelope_sum (G,e0,op) t y)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun u -> ASSUME_TAC(UNDISCH(ISPECL [`G:A->bool`; `e0:A`; `op:A->A->A`;
                                     u; `y:K->A`] RH_ENVELOPE_SUM_IN)))
   [`s:K->bool`; `t:K->bool`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_ENVELOPE_MONOIDAL_EXT) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[rh_envelope_sum] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `{j:K | j IN s UNION t /\ (y:K->A) j IN G} =
                {j | j IN s /\ y j IN G} UNION {j | j IN t /\ y j IN G}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPECL
    [`y:K->A`; `{j:K | j IN s /\ (y:K->A) j IN G}`;
     `{j:K | j IN t /\ (y:K->A) j IN G}`] (MATCH_MP
    (INST_TYPE [`:K`,`:A`; `:A`,`:B`] ITERATE_UNION) th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let RH_ENVELOPE_SUM_IMAGE = prove
 (`!G e0 (op:A->A->A) (f:J->K) s y.
        rh_envelope_monoid (G,e0,op) /\
        (!x x'. x IN s /\ x' IN s /\ f x = f x' ==> x = x')
        ==> rh_envelope_sum (G,e0,op) (IMAGE f s) y =
            rh_envelope_sum (G,e0,op) s (y o f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_envelope_sum] THEN
  SUBGOAL_THEN `{i:K | i IN IMAGE (f:J->K) s /\ (y:K->A) i IN G} =
                IMAGE f {j | j IN s /\ (y o f) j IN G}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; o_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_ENVELOPE_MONOIDAL_EXT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    (INST_TYPE [`:J`,`:A`; `:K`,`:B`; `:A`,`:C`] ITERATE_IMAGE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let RH_ENVELOPE_SUM_MAP = prove
 (`!G e0 (op:A->A->A) G2 e2 (op2:B->B->B) e (s:K->bool) y.
        rh_envelope_monoid (G,e0,op) /\ rh_envelope_monoid (G2,e2,op2) /\
        (!x. x IN G ==> e x IN G2) /\
        (!x y. x IN G /\ y IN G ==> e (op x y) = op2 (e x) (e y)) /\
        e e0 = e2 /\ FINITE s /\ (!i. i IN s ==> y i IN G)
        ==> e (rh_envelope_sum (G,e0,op) s y) =
            rh_envelope_sum (G2,e2,op2) s (e o y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th))))))) THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RH_ENVELOPE_SUM_CLAUSES; IN_INSERT; o_THM; RH_ENVELOPE_SUM_IN]);;

let RH_ENVELOPE_OFFERS_NONEMPTY = prove
 (`!G z (op:A->A->A) f x.
        rh_envelope_monoid (G,z,op) /\ x IN G
        ==> f x IN rh_envelope_offers (G,z,op) f x /\
            ~(rh_envelope_offers (G,z,op) f x = {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SET_RULE `(a:real) IN s ==> a IN s /\ ~(s = {})`) THEN
  REWRITE_TAC[rh_envelope_offers; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`{0}`; `\i:num. (x:A)`] THEN
  ASM_SIMP_TAC[FINITE_SING; RH_ENVELOPE_SUM_SING; SUM_SING]);;

let RH_ENVELOPE_OFFERS_POS = prove
 (`!G z (op:A->A->A) f x r.
        (!x. x IN G ==> &0 <= f x) /\ r IN rh_envelope_offers (G,z,op) f x
        ==> &0 <= r`,
  REWRITE_TAC[rh_envelope_offers; IN_ELIM_THM] THEN ASM_SMT_TAC[SUM_POS_LE]);;

let RH_ENVELOPE_HULL_GLB = prove
 (`!G z (op:A->A->A) f x.
        rh_envelope_monoid (G,z,op) /\ (!x. x IN G ==> &0 <= f x) /\ x IN G
        ==> (!r. r IN rh_envelope_offers (G,z,op) f x
                 ==> rh_envelope_hull (G,z,op) f x <= r) /\
            (!b. (!r. r IN rh_envelope_offers (G,z,op) f x ==> b <= r)
                 ==> b <= rh_envelope_hull (G,z,op) f x)`,
  ASM_SMT_TAC[rh_envelope_hull; INF; RH_ENVELOPE_OFFERS_NONEMPTY;
    RH_ENVELOPE_OFFERS_POS]);;

let RH_ENVELOPE_HULL_NONNEG = prove
 (`!G z (op:A->A->A) f x.
        rh_envelope_monoid (G,z,op) /\ (!x. x IN G ==> &0 <= f x) /\ x IN G
        ==> &0 <= rh_envelope_hull (G,z,op) f x`,
  ASM_SMT_TAC[RH_ENVELOPE_HULL_GLB; RH_ENVELOPE_OFFERS_POS]);;

let RH_ENVELOPE_HULL_LE = prove
 (`!G z (op:A->A->A) f x.
        rh_envelope_monoid (G,z,op) /\ (!x. x IN G ==> &0 <= f x) /\ x IN G
        ==> rh_envelope_hull (G,z,op) f x <= f x`,
  ASM_SMT_TAC[RH_ENVELOPE_HULL_GLB; RH_ENVELOPE_OFFERS_NONEMPTY]);;

let RH_ENVELOPE_HULL_ZERO = prove
 (`!G z (op:A->A->A) f.
        rh_envelope_monoid (G,z,op) /\ (!x. x IN G ==> &0 <= f x)
        ==> rh_envelope_hull (G,z,op) f z = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN G` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_envelope_monoid]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_LE_ANTISYM; RH_ENVELOPE_HULL_NONNEG] THEN
  MP_TAC(ISPECL [`G:A->bool`; `z:A`; `op:A->A->A`; `f:A->real`; `z:A`]
         RH_ENVELOPE_HULL_GLB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[rh_envelope_offers; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_EMPTY; SUM_CLAUSES; RH_ENVELOPE_SUM_CLAUSES]);;

let RH_ENVELOPE_OFFERS_ADD = prove
 (`!G z (op:A->A->A) f x y r1 r2.
        rh_envelope_monoid (G,z,op) /\
        r1 IN rh_envelope_offers (G,z,op) f x /\
        r2 IN rh_envelope_offers (G,z,op) f y
        ==> r1 + r2 IN rh_envelope_offers (G,z,op) f (op x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_envelope_offers; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s1:num->bool` (X_CHOOSE_THEN `y1:num->A` STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `s2:num->bool` (X_CHOOSE_THEN `y2:num->A` STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `w = \i. if EVEN i then (y1:num->A) (i DIV 2) else y2 (i DIV 2)` THEN
  EXISTS_TAC `IMAGE (\i. 2 * i) s1 UNION IMAGE (\i. 2 * i + 1) s2` THEN
  EXISTS_TAC `w:num->A` THEN
  SUBGOAL_THEN `(w:num->A) o (\i. 2 * i) = y1 /\ w o (\i. 2 * i + 1) = y2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN SIMP_TAC[FUN_EQ_THM; o_THM; EVEN_ADD; EVEN_MULT; ARITH;
      DIV_MULT; DIV_MULT_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (IMAGE (\i. 2 * i) s1) (IMAGE (\i. 2 * i + 1) s2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[prove(`!a b. ~(2 * a = 2 * b + 1)`,
      REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
      REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH])];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
    ASM_SMT_TAC[IN_IMAGE];
    ASM_SMT_TAC[RH_ENVELOPE_SUM_UNION; FINITE_IMAGE; RH_ENVELOPE_SUM_IMAGE];
    ASM_SIMP_TAC[SUM_UNION; FINITE_IMAGE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o rand o snd) THEN
    ANTS_TAC THENL [ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o rand o snd) THEN
    ANTS_TAC THENL [ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FUN_EQ_THM; o_THM]) THEN
    ASM_REWRITE_TAC[o_DEF]]);;

let RH_ENVELOPE_HULL_ADD_LE = prove
 (`!G z (op:A->A->A) f x y.
        rh_envelope_monoid (G,z,op) /\ (!x. x IN G ==> &0 <= f x) /\
        x IN G /\ y IN G
        ==> rh_envelope_hull (G,z,op) f (op x y) <=
            rh_envelope_hull (G,z,op) f x + rh_envelope_hull (G,z,op) f y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(op:A->A->A) x y IN G` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_envelope_monoid]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A->bool`; `z:A`; `op:A->A->A`; `f:A->real`]
         RH_ENVELOPE_HULL_GLB) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun glb ->
    let gx = MP (SPEC `x:A` glb) (ASSUME `(x:A) IN G`)
    and gy = MP (SPEC `y:A` glb) (ASSUME `(y:A) IN G`)
    and gxy = MP (SPEC `(op:A->A->A) x y` glb)
                 (ASSUME `(op:A->A->A) x y IN G`) in
    MATCH_MP_TAC(REAL_ARITH `a - c <= b ==> a <= b + c`) THEN
    MATCH_MP_TAC(CONJUNCT2 gx) THEN X_GEN_TAC `r1:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a - r <= b ==> a - b <= r`) THEN
    MATCH_MP_TAC(CONJUNCT2 gy) THEN X_GEN_TAC `r2:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `a <= r1 + r2 ==> a - r1 <= r2`) THEN
    MATCH_MP_TAC(CONJUNCT1 gxy) THEN
    MATCH_MP_TAC RH_ENVELOPE_OFFERS_ADD THEN ASM_REWRITE_TAC[]));;

let RH_ENVELOPE_HULL_SUM_LE = prove
 (`!G z (op:A->A->A) f (s:J->bool) x.
        rh_envelope_monoid (G,z,op) /\ (!x. x IN G ==> &0 <= f x) /\
        FINITE s /\ (!i. i IN s ==> x i IN G)
        ==> rh_envelope_hull (G,z,op) f (rh_envelope_sum (G,z,op) s x) <=
            sum s (\i. rh_envelope_hull (G,z,op) f (x i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th)))) THEN
  SPEC_TAC(`s:J->bool`,`s:J->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  MP_TAC(ISPECL [`G:A->bool`; `z:A`; `op:A->A->A`]
    (INST_TYPE [`:J`,`:K`] RH_ENVELOPE_SUM_CLAUSES)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES; RH_ENVELOPE_HULL_ZERO; REAL_LE_REFL] THEN
  MAP_EVERY X_GEN_TAC [`i:J`; `s:J->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN ASM_SMT_TAC[RH_ENVELOPE_HULL_ADD_LE;
    RH_ENVELOPE_SUM_IN]);;

let RH_ENVELOPE_HULL_MAP_LE_MUL = prove
 (`!G z (op:A->A->A) G2 z2 (op2:B->B->B) f g e r x.
        rh_envelope_monoid (G,z,op) /\ rh_envelope_monoid (G2,z2,op2) /\
        (!x. x IN G ==> &0 <= f x) /\ (!y. y IN G2 ==> &0 <= g y) /\
        (!x. x IN G ==> e x IN G2) /\
        (!x y. x IN G /\ y IN G ==> e (op x y) = op2 (e x) (e y)) /\
        e z = z2 /\
        &0 <= r /\ (!x. x IN G ==> g (e x) <= r * f x) /\ x IN G
        ==> rh_envelope_hull (G2,z2,op2) g (e x) <=
            r * rh_envelope_hull (G,z,op) f x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!ro. ro IN rh_envelope_offers (G,z,op) f x
         ==> rh_envelope_hull (G2,z2,op2) g ((e:A->B) x) <= r * ro`
  ASSUME_TAC THENL
   [X_GEN_TAC `ro:real` THEN REWRITE_TAC[rh_envelope_offers; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `y:num->A`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl o
      (fun th -> if is_eq(concl th) && rand(concl th) = `x:A` then th
                 else failwith "no"))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A->bool`; `z:A`; `op:A->A->A`; `G2:B->bool`; `z2:B`;
                   `op2:B->B->B`; `e:A->B`; `s:num->bool`; `y:num->A`]
           (INST_TYPE [`:num`,`:K`] RH_ENVELOPE_SUM_MAP)) THEN
    ASM_SMT_TAC[REAL_LE_TRANS; RH_ENVELOPE_HULL_SUM_LE; o_THM; SUM_LMUL; SUM_LE;
      RH_ENVELOPE_HULL_LE];
    ALL_TAC] THEN
  ASM_CASES_TAC `r = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(f:A->real) x`) THEN
    ASM_SIMP_TAC[RH_ENVELOPE_OFFERS_NONEMPTY; REAL_MUL_LZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; RH_ENVELOPE_HULL_GLB]);;
