(* ========================================================================= *)
(* Coupling motions: an abstract bootstrapping lemma for the simultaneous    *)
(* convexity of price. A family F of cost landscapes f on the placements     *)
(* z : M -> S of the moving legs has the splitting property                  *)
(* (rh_price_joint_splits) if one leg can always be split, at a prescribed   *)
(* shift and up to a small loss at a target placement. Then every f in F is  *)
(* convex along simultaneous motion of finitely many legs                    *)
(* (RH_PRICE_JOINT_SPLITS_JOINT).                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Sites S and legs M are types, d:S->S->real; F is a predicate on        *)
(*    functions (M->S)->real (named FF: F is a HOL constant).                *)
(*  - The update of z at i by b is written out,                              *)
(*    (\j. if j = i then b else z j).                                        *)
(*  - t in the unit interval is &0 <= t /\ t <= &1; a finite set of legs is  *)
(*    a set s with FINITE s.                                                 *)
(*  - RH_PRICE_JOINT_PULL_START, RH_PRICE_JOINT_PULL_STOP and                *)
(*    RH_PRICE_JOINT_COUPLE are internal lemmas.                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_price_joint_between = new_definition
 `rh_price_joint_between (d:S->S->real) a b x t <=>
        d a x = t * d a b /\ d x b = (&1 - t) * d a b`;;

let rh_price_joint_pull = new_definition
 `rh_price_joint_pull (d:S->S->real) (i:M) a b c (f:(M->S)->real) g <=>
        !z t. &0 <= t /\ t <= &1 /\ rh_price_joint_between d a b (z i) t
              ==> g z <= f z /\
                  g z <= f (\j. if j = i then b else z j) + (&1 - t) * c`;;

let rh_price_joint_splits = new_definition
 `rh_price_joint_splits (d:S->S->real) (FF:((M->S)->real)->bool) <=>
        !f. FF f
            ==> !i a b z c e.
                  &0 < e
                  ==> ?g. FF g /\ f z <= g z + e /\
                          (rh_price_joint_pull d i a b c f g \/
                           rh_price_joint_pull d i b a (--c) f g)`;;

(* ------------------------------------------------------------------------- *)
(* Proof steps (RH_PRICE_JOINT_PULL_START, _PULL_STOP, _COUPLE).             *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_JOINT_EPS = prove
 (`!x y. (!e. &0 < e ==> x <= y + e) ==> x <= y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x - y) / &2`) THEN ASM_REAL_ARITH_TAC);;

let RH_PRICE_JOINT_PULL_START = prove
 (`!(d:S->S->real) (i:M) a b c f g.
        (!x. d x x = &0) /\ rh_price_joint_pull d i a b c f g
        ==> !z. z i = a
                ==> g z <= f z /\ g z <= f (\j. if j = i then b else z j) + c`,
  REWRITE_TAC[rh_price_joint_pull] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`z:M->S`; `&0`]) THEN
  ASM_SMT_TAC[rh_price_joint_between]);;

let RH_PRICE_JOINT_PULL_STOP = prove
 (`!(d:S->S->real) (i:M) a b c f g.
        (!x. d x x = &0) /\ rh_price_joint_pull d i a b c f g
        ==> !z. z i = b ==> g z <= f z`,
  REWRITE_TAC[rh_price_joint_pull] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`z:M->S`; `&1`]) THEN
  ASM_SMT_TAC[rh_price_joint_between]);;

let RH_PRICE_JOINT_UPDATE_IDEM = prove
 (`!(z:M->S) i a b.
        (\j. if j = i then b else (\j. if j = i then a else z j) j) =
        (\j. if j = i then b else z j)`,
  REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]);;

let RH_PRICE_JOINT_UPDATE_SELF = prove
 (`!(z:M->S) i. (\j. if j = i then z i else z j) = z`,
  REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]);;

let RH_PRICE_JOINT_COUPLE = prove
 (`!(d:S->S->real) (FF:((M->S)->real)->bool) f i p q z e.
        rh_price_joint_splits d FF /\ (!x. d x x = &0) /\ FF f /\ &0 < e
        ==> ?g. FF g /\ f z <= g z + e /\ g p <= f p /\ g q <= f q /\
                g (\j. if j = i then p i else q j) +
                g (\j. if j = i then q i else p j) <=
                (f p + f q + f (\j. if j = i then p i else q j) +
                 f (\j. if j = i then q i else p j)) / &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_price_joint_splits] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:(M->S)->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`i:M`; `(p:M->S) i`; `(q:M->S) i`; `z:M->S`;
    `(f p - f (\j. if j = i then (q:M->S) i else p j) +
      f (\j. if j = i then (p:M->S) i else q j) - f q) / &2`; `e:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(M->S)->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:(M->S)->real` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    let dth = ASSUME `!x:S. (d:S->S->real) x x = &0` in
    MP_TAC(MATCH_MP RH_PRICE_JOINT_PULL_START (CONJ dth th)) THEN
    MP_TAC(MATCH_MP RH_PRICE_JOINT_PULL_STOP (CONJ dth th))) THEN
  DISCH_THEN(fun stop -> DISCH_THEN(fun start ->
    MAP_EVERY (fun t -> MP_TAC(SPEC t stop) THEN MP_TAC(SPEC t start))
     [`p:M->S`; `q:M->S`; `(\j. if j = i then (p:M->S) i else q j)`;
      `(\j. if j = i then (q:M->S) i else p j)`])) THEN
  REWRITE_TAC[RH_PRICE_JOINT_UPDATE_IDEM; RH_PRICE_JOINT_UPDATE_SELF] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Convexity in one leg.                                                     *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_JOINT_SINGLE = prove
 (`!(d:S->S->real) (FF:((M->S)->real)->bool) f i a b z t.
        rh_price_joint_splits d FF /\ (!x y. d x y = d y x) /\ FF f /\
        &0 <= t /\ t <= &1 /\ rh_price_joint_between d a b (z i) t
        ==> f z <= (&1 - t) * f (\j. if j = i then a else z j) +
                   t * f (\j. if j = i then b else z j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_price_joint_splits] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_PRICE_JOINT_EPS THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:(M->S)->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`i:M`; `a:S`; `b:S`; `z:M->S`;
    `f (\j. if j = i then a else (z:M->S) j) -
     f (\j. if j = i then b else (z:M->S) j)`; `e:real`]) THEN
  ASM_REWRITE_TAC[rh_price_joint_pull] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(M->S)->real` STRIP_ASSUME_TAC) THENL
   [ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:M->S`; `&1 - t`]) THEN
    ASM_SMT_TAC[rh_price_joint_between]]);;

(* ------------------------------------------------------------------------- *)
(* Joint convexity: halving the off-diagonal coefficient, then a limit.      *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_JOINT_LIMIT = prove
 (`!a b c t. &0 <= t /\ t <= &1 /\
             (!n. a <= b + ((&1 - t) * t * inv(&2) pow n) * c)
             ==> a <= b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`inv(&2)`; `(a - b) / (abs c + &1)`] REAL_ARCH_POW_INV) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV];
    DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ABBREV_TAC `v = inv(&2) pow n` THEN
  SUBGOAL_THEN `&0 <= (&1 - t) * t /\ &0 <= (&1 - (&1 - t) * t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * &1 ==> &0 <= &1 - x * y`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ((&1 - t) * t * v) * (abs c - c)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 - (&1 - t) * t) * (v * abs c)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `v * abs c < a - b` MP_TAC THENL
   [ALL_TAC;
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `(a - b) / (abs c + &1) * abs c` THEN ASM_SMT_TAC[REAL_LE_RMUL;
    REAL_DIV_RMUL; REAL_POW_LE]);;

let RH_PRICE_JOINT_STEP = prove
 (`!(d:S->S->real) (FF:((M->S)->real)->bool) t i p q z.
        rh_price_joint_splits d FF /\ (!x. d x x = &0) /\
        (!x y. d x y = d y x) /\ &0 <= t /\ t <= &1 /\
        rh_price_joint_between d (p i) (q i) (z i) t /\
        (!f a. FF f
               ==> f (\j. if j = i then a else z j) <=
                   (&1 - t) * f (\j. if j = i then a else p j) +
                   t * f (\j. if j = i then a else q j))
        ==> !n f. FF f
                  ==> f z <= (&1 - t - (&1 - t) * t * inv(&2) pow n) * f p +
                             (t - (&1 - t) * t * inv(&2) pow n) * f q +
                             ((&1 - t) * t * inv(&2) pow n) *
                             (f (\j. if j = i then p i else q j) +
                              f (\j. if j = i then q i else p j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  X_GEN_TAC `f:(M->S)->real` THEN DISCH_TAC THENL
   [
    MP_TAC(ISPECL [`d:S->S->real`; `FF:((M->S)->real)->bool`;
                   `f:(M->S)->real`; `i:M`; `(p:M->S) i`; `(q:M->S) i`;
                   `z:M->S`; `t:real`] RH_PRICE_JOINT_SINGLE) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`f:(M->S)->real`; `(p:M->S) i`] th) THEN
                            MP_TAC(SPECL [`f:(M->S)->real`; `(q:M->S) i`] th)) THEN
    ASM_REWRITE_TAC[RH_PRICE_JOINT_UPDATE_SELF] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH `a <= b ==> &0 <= b - a`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_LE_MUL o CONJ (ASSUME `&0 <= t`)) THEN
    DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH `a <= b ==> &0 <= b - a`)) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PRICE_JOINT_EPS THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_PRICE_JOINT_COUPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(M->S)->real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:(M->S)->real`) THEN ASM_REWRITE_TAC[real_pow] THEN
  ABBREV_TAC `v = inv(&2) pow n` THEN
  SUBGOAL_THEN `&0 <= v /\ v <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE; REAL_POW_1_LE]; ALL_TAC] THEN
  ABBREV_TAC `u = (&1 - t) * t * v` THEN
  SUBGOAL_THEN `&0 <= u /\ u <= (&1 - t) * t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_ASSOC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - t) * t <= &1 - t /\ (&1 - t) * t <= t` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID]] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_RMUL; REAL_ARITH `t <= &1 ==> &0 <= &1 - t`;
                 REAL_ARITH `&0 <= t ==> &1 - t <= &1`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 - t) * t * inv(&2) * v = u / &2` SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (&1 - t - u) * (f p - g p) /\ &0 <= (t - u) * (f q - g q) /\
    &0 <= u * ((f p + f q + f (\j. if j = i then (p:M->S) i else q j) +
                f (\j. if j = i then q i else p j)) / &2 -
               (g (\j. if j = i then p i else q j) +
                g (\j. if j = i then q i else p j)))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `f (z:M->S) <= g z + e` THEN REAL_ARITH_TAC]);;

let RH_PRICE_JOINT_INDUCT = prove
 (`!(d:S->S->real) (FF:((M->S)->real)->bool) t.
        rh_price_joint_splits d FF /\
        (!x. d x x = &0) /\ (!x y. d x y = d y x) /\ &0 <= t /\ t <= &1
        ==> !s. FINITE s
                ==> !f p q z.
                      (!i. rh_price_joint_between d (p i) (q i) (z i) t) /\
                      (!i. ~(i IN s) ==> p i = z i /\ q i = z i) /\ FF f
                      ==> f z <= (&1 - t) * f p + t * f q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:M`; `s:M->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PRICE_JOINT_STEP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:(M->S)->real`; `a:S`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[rh_price_joint_between];
    DISCH_THEN(MP_TAC o SPEC `f:(M->S)->real` o ONCE_REWRITE_RULE[SWAP_FORALL_THM])] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_PRICE_JOINT_LIMIT THEN
  EXISTS_TAC `f (\j. if j = i then (p:M->S) i else q j) +
              f (\j. if j = i then (q:M->S) i else p j) - f p - f q` THEN
  EXISTS_TAC `t:real` THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Joint convexity along simultaneous motion of a finite set of legs.        *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_JOINT_SPLITS_JOINT = prove
 (`!(d:S->S->real) (FF:((M->S)->real)->bool) f s t p q z.
        rh_price_joint_splits d FF /\
        (!x. d x x = &0) /\ (!x y. d x y = d y x) /\
        FINITE s /\ &0 <= t /\ t <= &1 /\
        (!i. rh_price_joint_between d (p i) (q i) (z i) t) /\
        (!i. ~(i IN s) ==> p i = z i /\ q i = z i) /\ FF f
        ==> f z <= (&1 - t) * f p + t * f q`,
  ASM_SMT_TAC[RH_PRICE_JOINT_INDUCT]);;
