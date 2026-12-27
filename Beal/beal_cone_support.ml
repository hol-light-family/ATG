(* ========================================================================= *)
(* Support file of the measurement calculus: finite sums in a commutative    *)
(* monoid that lives on a CARRIER (a subset of a HOL type): bodies, legs,    *)
(* tests. The operation of such a monoid is a constant with laws for valid   *)
(* arguments only, so iterate does not apply directly. As ring_sum           *)
(* (Library/ringtheory.ml) the operation is patched outside the carrier.     *)
(*                                                                           *)
(*   beal_cone_cmonoid (c,add,z)     the operation add with neutral element  *)
(*                                   z is a commutative monoid on the set c  *)
(*   beal_cone_csum_op (c,add,z)     the patched operation (total)           *)
(*   beal_cone_csum (c,add,z) J f    the sum of f j over the j in J with     *)
(*                                   f j IN c (z if J is empty, and if       *)
(*                                   infinitely many f j differ from z)      *)
(*                                                                           *)
(* A particular sum is defined as beal_cone_csum (the monoid) J f, with one  *)
(* statement that the triple is a monoid; the clauses and the reindexing     *)
(* lemmas come from here (so beal_cone_body_sum of Beal/beal_cone_body.ml).  *)
(* The four reindexing theorems are ITERATE_UNION, ITERATE_IMAGE, ITERATE_OP *)
(* and the clauses for the patched operation, which is the given one on the  *)
(* carrier, where the sums lie (BEAL_CONE_CSUM_IN). BEAL_CONE_CSUM_IMAGE     *)
(* needs no finiteness.                                                      *)
(* For users: the type of the index set is the type variable K (in           *)
(* BEAL_CONE_CSUM_IMAGE the new index set has type L); if your own types     *)
(* have these names, instantiate the types (INST_TYPE) before matching.      *)
(* Inputs: Beal/beal_prelude.ml (iterate).                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_cone_cmonoid = new_definition
 `beal_cone_cmonoid (c:A->bool,add:A->A->A,z:A) <=>
    z IN c /\
    (!x y. x IN c /\ y IN c ==> add x y IN c) /\
    (!x y. x IN c /\ y IN c ==> add x y = add y x) /\
    (!x y w. x IN c /\ y IN c /\ w IN c
             ==> add x (add y w) = add (add x y) w) /\
    (!x. x IN c ==> add z x = x)`;;

let beal_cone_csum_op = new_definition
 `beal_cone_csum_op (c:A->bool,add:A->A->A,z:A) =
    \x y. if x IN c /\ y IN c then add x y
          else if x IN c then y
          else if y IN c then x
          else @w. ~(w IN c)`;;

let beal_cone_csum = new_definition
 `beal_cone_csum (c:A->bool,add:A->A->A,z:A) (J:K->bool) (f:K->A) =
    iterate (beal_cone_csum_op (c,add,z)) {j | j IN J /\ f j IN c} f`;;

(* ------------------------------------------------------------------------- *)
(* The patched operation is monoidal with neutral element z.                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_CSUM_NEUTRAL = prove
 (`!(c:A->bool) add z.
        beal_cone_cmonoid (c,add,z)
        ==> neutral (beal_cone_csum_op (c,add,z)) = z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_cmonoid] THEN STRIP_TAC THEN
  REWRITE_TAC[neutral; beal_cone_csum_op] THEN
  ASM_SMT_TAC[]);;

let BEAL_CONE_CSUM_MONOIDAL = prove
 (`!(c:A->bool) add z.
        beal_cone_cmonoid (c,add,z)
        ==> monoidal (beal_cone_csum_op (c,add,z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[monoidal; MATCH_MP BEAL_CONE_CSUM_NEUTRAL th]) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[beal_cone_cmonoid; beal_cone_csum_op] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sum: typing, clauses, congruence.                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_CSUM_IN = prove
 (`!(c:A->bool) add z (J:K->bool) f.
        beal_cone_cmonoid (c,add,z) ==> beal_cone_csum (c,add,z) J f IN c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_csum] THEN
  FIRST_ASSUM(MP_TAC o ISPEC `\x:A. x IN c` o
    MATCH_MP (INST_TYPE [`:K`,`:A`] ITERATE_CLOSED) o
    MATCH_MP BEAL_CONE_CSUM_MONOIDAL) THEN
  ASM_SMT_TAC[BEAL_CONE_CSUM_NEUTRAL; beal_cone_cmonoid; beal_cone_csum_op]);;

let BEAL_CONE_CSUM_CLAUSES = prove
 (`!(c:A->bool) add z.
        beal_cone_cmonoid (c,add,z)
        ==> (!f:K->A. beal_cone_csum (c,add,z) {} f = z) /\
            (!x (f:K->A) s.
                FINITE s
                ==> beal_cone_csum (c,add,z) (x INSERT s) f =
                    (if f x IN c ==> x IN s
                     then beal_cone_csum (c,add,z) s f
                     else add (f x) (beal_cone_csum (c,add,z) s f)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cone_csum; SET_RULE `{x:K | x IN {} /\ P x} = {}`;
    INSERT_RESTRICT] THEN
  REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
  ASM_SIMP_TAC[ITERATE_CLAUSES; BEAL_CONE_CSUM_MONOIDAL;
    BEAL_CONE_CSUM_NEUTRAL; FINITE_RESTRICT; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`c:A->bool`; `add:A->A->A`; `z:A`; `s:K->bool`; `f:K->A`]
    BEAL_CONE_CSUM_IN) THEN
  ASM_SMT_TAC[beal_cone_csum; beal_cone_csum_op]);;

let BEAL_CONE_CSUM_EQ = prove
 (`!(c:A->bool) add z (J:K->bool) f g.
        beal_cone_cmonoid (c,add,z) /\ (!j. j IN J ==> f j = g j)
        ==> beal_cone_csum (c,add,z) J f = beal_cone_csum (c,add,z) J g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_csum] THEN
  SUBGOAL_THEN `{j:K | j IN J /\ (f j:A) IN c} = {j | j IN J /\ g j IN c}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_CSUM_MONOIDAL; ITERATE_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Reindexing (a singleton, a disjoint union, an injective image, the sum of *)
(* two families), stated once for all monoids on carriers.                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_CSUM_SING = prove
 (`!(c:A->bool) add z (f:K->A) x.
        beal_cone_cmonoid (c,add,z) /\ f x IN c
        ==> beal_cone_csum (c,add,z) {x} f = f x`,
  ASM_SMT_TAC[BEAL_CONE_CSUM_CLAUSES; FINITE_EMPTY; beal_cone_cmonoid]);;

let BEAL_CONE_CSUM_UNION = prove
 (`!(c:A->bool) add z (f:K->A) s t.
        beal_cone_cmonoid (c,add,z) /\ FINITE s /\ FINITE t /\ DISJOINT s t
        ==> beal_cone_csum (c,add,z) (s UNION t) f =
            add (beal_cone_csum (c,add,z) s f) (beal_cone_csum (c,add,z) t f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:A->bool`; `add:A->A->A`; `z:A`; `s:K->bool`; `f:K->A`]
    BEAL_CONE_CSUM_IN) THEN
  MP_TAC(ISPECL [`c:A->bool`; `add:A->A->A`; `z:A`; `t:K->bool`; `f:K->A`]
    BEAL_CONE_CSUM_IN) THEN
  ASM_REWRITE_TAC[beal_cone_csum] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `{j:K | j IN s UNION t /\ (f j:A) IN c} =
    {j | j IN s /\ f j IN c} UNION {j | j IN t /\ f j IN c}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_CSUM_MONOIDAL) THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP (INST_TYPE [`:K`,`:A`] ITERATE_UNION) th) o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    UNDISCH_TAC `DISJOINT (s:K->bool) t` THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[beal_cone_csum_op]);;

let BEAL_CONE_CSUM_IMAGE = prove
 (`!(c:A->bool) add z (f:K->A) (g:L->K) s.
        beal_cone_cmonoid (c,add,z) /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y)
        ==> beal_cone_csum (c,add,z) (IMAGE g s) f =
            beal_cone_csum (c,add,z) s (\x. f (g x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_csum] THEN
  SUBGOAL_THEN
   `{j:K | j IN IMAGE (g:L->K) s /\ (f j:A) IN c} =
    IMAGE g {x | x IN s /\ f (g x) IN c}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_CONE_CSUM_MONOIDAL; ITERATE_IMAGE; o_DEF]);;

let BEAL_CONE_CSUM_ADD = prove
 (`!(c:A->bool) add z (f:K->A) g s.
        beal_cone_cmonoid (c,add,z) /\ FINITE s /\
        (!j. j IN s ==> f j IN c /\ g j IN c)
        ==> beal_cone_csum (c,add,z) s (\j. add (f j) (g j)) =
            add (beal_cone_csum (c,add,z) s f) (beal_cone_csum (c,add,z) s g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:A->bool`; `add:A->A->A`; `z:A`; `s:K->bool`; `f:K->A`]
    BEAL_CONE_CSUM_IN) THEN
  MP_TAC(ISPECL [`c:A->bool`; `add:A->A->A`; `z:A`; `s:K->bool`; `g:K->A`]
    BEAL_CONE_CSUM_IN) THEN
  ASM_REWRITE_TAC[beal_cone_csum] THEN
  SUBGOAL_THEN
   `{j:K | j IN s /\ (f j:A) IN c} = s /\
    {j:K | j IN s /\ (g j:A) IN c} = s /\
    {j:K | j IN s /\ (add (f j) (g j):A) IN c} = s`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[beal_cone_cmonoid];
    REPEAT DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_CSUM_MONOIDAL) THEN
  TRANS_TAC EQ_TRANS
   `iterate (beal_cone_csum_op (c:A->bool,add,z)) (s:K->bool)
      (\j. beal_cone_csum_op (c,add,z) (f j) (g j))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP (INST_TYPE [`:K`,`:A`] ITERATE_EQ) th)) THEN
    ASM_SIMP_TAC[beal_cone_csum_op];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP (INST_TYPE [`:K`,`:A`] ITERATE_OP) th]) THEN
  ASM_SMT_TAC[beal_cone_csum_op]);;

type_invention_error := false;;
