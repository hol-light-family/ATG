(* ========================================================================= *)
(* Building sequences of births. Proof rules for rh_birth_can that reflect   *)
(* the linear order of a construction: pure computations, binding with       *)
(* budget bookkeeping, mapping, weakening, postponing to a later state, and  *)
(* putting independent constructions together (RH_BIRTH_CAN_PROD,            *)
(* RH_BIRTH_CAN_PI; RH_RESONANCE_BUILD_LANES for n lanes of pairs).          *)
(*                                                                           *)
(*   RH_BIRTH_CAN_MONO, _PURE, _BIND, _THEN_DO, _MAP, _WEAKEN, _PUSH, _PROD, *)
(*   _PI, RH_RESONANCE_BUILD_LANES                                           *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_birth_defs.ml. The properties P, Q are    *)
(* predicates on (state, extension, signal); the quantifications over        *)
(* states Tv and extensions f of S to Tv in the premises carry               *)
(* rh_birth_state and rh_birth_hom. All rh_birth_can in a statement share    *)
(* the phantom coefficient types (:K) (:L). Pairs of signals are HOL pairs   *)
(* (FST, SND). RH_BIRTH_CAN_PI is stated over a FINITE index set J of any    *)
(* type I with one signal type A (a family of types becomes one sum or       *)
(* record type where the rule is used); the total error is sum J e; the      *)
(* signal is x:idx->I->A. RH_BIRTH_CAN_PURE and RH_BIRTH_CAN_PI assume       *)
(* rh_birth_state S (for empty J nothing else gives it).                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_birth_square.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BIRTH_CAN_MONO = prove
 (`!(S:(real^2)view) e d (P:(real^2)view->(idx->idx)->(idx->A)->bool)
    (kty:K->bool) (lty:L->bool).
        rh_birth_can S e P kty lty /\ e <= d ==> rh_birth_can S d P kty lty`,
  REWRITE_TAC[rh_birth_can] THEN MESON_TAC[RH_BIRTH_BORN_MONO]);;

let RH_BIRTH_CAN_PURE = prove
 (`!(S:(real^2)view) e (P:(real^2)view->(idx->idx)->(idx->A)->bool) x
    (kty:K->bool) (lty:L->bool).
        rh_birth_state S /\ &0 <= e /\
        (!Tv f. rh_birth_state Tv /\ rh_birth_hom S Tv f ==> P Tv f (x o f))
        ==> rh_birth_can S e P kty lty`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_birth_can] THEN
  ASM_SMT_TAC[RH_BIRTH_BORN_MONO; RH_BIRTH_BORN_REFL; I_O_ID]);;

let RH_BIRTH_CAN_BIND = prove
 (`!(S:(real^2)view) e d budget
    (P:(real^2)view->(idx->idx)->(idx->A)->bool)
    (Q:(real^2)view->(idx->idx)->(idx->B)->bool) (kty:K->bool) (lty:L->bool).
        rh_birth_can S e P kty lty /\ e + d <= budget /\
        (!Tv f x. rh_birth_state Tv /\ rh_birth_hom S Tv f /\
                  (!U g. rh_birth_state U /\ rh_birth_hom Tv U g
                         ==> P U (f o g) (x o g))
                  ==> rh_birth_can Tv d (\U g. Q U (f o g)) kty lty)
        ==> rh_birth_can S budget Q kty lty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_birth_can] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x:idx->A`))))
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o SPECL [`Tv:(real^2)view`; `f:idx->idx`; `x:idx->A`]) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rh_birth_born]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(real^2)view` (X_CHOOSE_THEN `g:idx->idx`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:idx->B`)))) THEN
  MAP_EVERY EXISTS_TAC [`U:(real^2)view`; `(f:idx->idx) o (g:idx->idx)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BIRTH_BORN_MONO THEN EXISTS_TAC `e + d:real` THEN
    ASM_SMT_TAC[RH_BIRTH_BORN_TRANS];
    ASM_SMT_TAC[o_ASSOC]]);;

let RH_BIRTH_CAN_THEN_DO = prove
 (`!(S:(real^2)view) e d
    (P:(real^2)view->(idx->idx)->(idx->A)->bool)
    (Q:(real^2)view->(idx->idx)->(idx->B)->bool) (kty:K->bool) (lty:L->bool).
        rh_birth_can S e P kty lty /\
        (!Tv f x. rh_birth_state Tv /\ rh_birth_hom S Tv f /\
                  (!U g. rh_birth_state U /\ rh_birth_hom Tv U g
                         ==> P U (f o g) (x o g))
                  ==> rh_birth_can Tv (d - e) (\U g. Q U (f o g)) kty lty)
        ==> rh_birth_can S d Q kty lty`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BIRTH_CAN_BIND THEN
  ASM_SMT_TAC[]);;

let RH_BIRTH_CAN_MAP = prove
 (`!(S:(real^2)view) e
    (P:(real^2)view->(idx->idx)->(idx->A)->bool)
    (Q:(real^2)view->(idx->idx)->(idx->B)->bool) (ph:idx->A->B)
    (kty:K->bool) (lty:L->bool).
        rh_birth_can S e P kty lty /\
        (!Tv f x. rh_birth_state Tv /\ rh_birth_hom S Tv f /\ P Tv f x
                  ==> Q Tv f (\t. ph (f t) (x t)))
        ==> rh_birth_can S e Q kty lty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_birth_can] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `Tv:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x:idx->A`))))
    ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Tv:(real^2)view`; `f:idx->idx`] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `\t:idx. (ph:idx->A->B) ((f:idx->idx) t) ((x:idx->A) t)` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`U:(real^2)view`; `(f:idx->idx) o (g:idx->idx)`;
                                `(x:idx->A) o (g:idx->idx)`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_BIRTH_HOM_TRANS; rh_birth_born];
    REWRITE_TAC[o_DEF]]);;

let RH_BIRTH_CAN_WEAKEN = prove
 (`!(S:(real^2)view) e
    (P:(real^2)view->(idx->idx)->(idx->A)->bool)
    (P':(real^2)view->(idx->idx)->(idx->A)->bool) (kty:K->bool) (lty:L->bool).
        rh_birth_can S e P kty lty /\
        (!Tv f x. rh_birth_state Tv /\ rh_birth_hom S Tv f /\ P Tv f x
                  ==> P' Tv f x)
        ==> rh_birth_can S e P' kty lty`,
  ASM_SMT_TAC[rh_birth_can; RH_BIRTH_HOM_TRANS; rh_birth_born]);;

let RH_BIRTH_CAN_PUSH = prove
 (`!(S:(real^2)view) (Tv:(real^2)view) e g
    (P:(real^2)view->(idx->idx)->(idx->A)->bool) (kty:K->bool) (lty:L->bool).
        rh_birth_can S e P kty lty /\
        rh_birth_state Tv /\ rh_birth_hom S Tv g
        ==> rh_birth_can Tv e (\U i. P U (g o i)) kty lty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_birth_can] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `U0:(real^2)view` (X_CHOOSE_THEN `f:idx->idx`
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `x:idx->A`))))
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_birth_born]) THEN
  MP_TAC(ISPECL [`S:(real^2)view`; `U0:(real^2)view`; `Tv:(real^2)view`;
                 `f:idx->idx`; `g:idx->idx`]
                RH_BIRTH_SQUARE_EXISTS_OF_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(real^2)view` (X_CHOOSE_THEN `j:idx->idx`
    (X_CHOOSE_THEN `i:idx->idx` ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`V:(real^2)view`; `i:idx->idx`] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BIRTH_BORN_PUSH];
    ALL_TAC] THEN
  EXISTS_TAC `(x:idx->A) o (j:idx->idx)` THEN
  MAP_EVERY X_GEN_TAC [`W:(real^2)view`; `k:idx->idx`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:idx->idx) o (i:idx->idx) o (k:idx->idx) =
                (f:idx->idx) o (j:idx->idx) o k` SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; o_THM; rh_birth_square];
    ALL_TAC] THEN
  ASM_SMT_TAC[o_ASSOC; RH_BIRTH_HOM_TRANS; rh_birth_square]);;

let RH_BIRTH_CAN_PROD = prove
 (`!(S:(real^2)view) e d
    (P:(real^2)view->(idx->idx)->(idx->A)->bool)
    (Q:(real^2)view->(idx->idx)->(idx->B)->bool) (kty:K->bool) (lty:L->bool).
        rh_birth_can S e P kty lty /\ rh_birth_can S d Q kty lty
        ==> rh_birth_can S (e + d)
              (\U f (z:idx->A#B). P U f (\t. FST (z t)) /\
                                  Q U f (\t. SND (z t))) kty lty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_BIRTH_CAN_BIND THEN
  MAP_EVERY EXISTS_TAC [`e:real`; `d:real`;
    `P:(real^2)view->(idx->idx)->(idx->A)->bool`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MATCH_MP_TAC (INST_TYPE [`:B`,`:A`; `:A#B`,`:B`] RH_BIRTH_CAN_MAP) THEN
  MAP_EVERY EXISTS_TAC
   [`\U i. (Q:(real^2)view->(idx->idx)->(idx->B)->bool) U ((f:idx->idx) o i)`;
    `\t:idx y:B. ((x:idx->A) t,y)`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BIRTH_CAN_PUSH];
    BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SMT_TAC[o_DEF]]);;

let RH_BIRTH_CAN_PI = prove
 (`!(S:(real^2)view) (J:I->bool) (e:I->real)
    (P:I->(real^2)view->(idx->idx)->(idx->A)->bool)
    (kty:K->bool) (lty:L->bool).
        rh_birth_state S /\ FINITE J /\
        (!i. i IN J ==> rh_birth_can S (e i) (P i) kty lty)
        ==> rh_birth_can S (sum J e)
              (\Tv f (x:idx->I->A). !i. i IN J ==> P i Tv f (\t. x t i))
              kty lty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`J:I->bool`,`J:I->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_CLAUSES; RH_BIRTH_CAN_PURE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `J:I->bool`] THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  MATCH_MP_TAC (INST_TYPE [`:A#(I->A)`,`:A`; `:I->A`,`:B`] RH_BIRTH_CAN_MAP) THEN
  MAP_EVERY EXISTS_TAC
   [`\U f (z:idx->A#(I->A)).
       (P:I->(real^2)view->(idx->idx)->(idx->A)->bool) i U f (\t. FST (z t)) /\
       (\Tv f (x:idx->I->A). !j. j IN J ==> P j Tv f (\t. x t j)) U f
         (\t. SND (z t))`;
    `\s:idx (zz:A#(I->A)). \j:I. if j = i then FST zz else SND zz j`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_BIRTH_CAN_PROD; ETA_AX; IN_INSERT];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* n lanes, each a pair: a rule for the first components and a rule for the  *)
(* second ones, both at every lane j < n, give the rule for all the pairs    *)
(* at n times the sum of the two costs (RH_BIRTH_CAN_PI, RH_BIRTH_CAN_PROD). *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_BUILD_LANES = prove
 (`!(S:(real^2)view) e d (G:num->bool) (H:num->bool)
    (P:num->(real^2)view->(idx->idx)->(idx->A)->bool)
    (Q:num->(real^2)view->(idx->idx)->(idx->B)->bool)
    (kty:K->bool) (lty:L->bool).
        (!j. G j ==> rh_birth_can S e (P j) kty lty) /\
        (!j. H j ==> rh_birth_can S d (Q j) kty lty)
        ==> !n. rh_birth_state S /\ (!j. j < n ==> G j /\ H j)
                ==> rh_birth_can S (&n * (e + d))
                      (\Tv f (z:idx->num->A#B).
                           !j. j < n ==> P j Tv f (\t. FST (z t j)) /\
                                         Q j Tv f (\t. SND (z t j)))
                      kty lty`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:(real^2)view`; `{j:num | j < n}`; `\j:num. e + d:real`;
    `\j (Tv:(real^2)view) (f:idx->idx) (z:idx->A#B).
        (P:num->(real^2)view->(idx->idx)->(idx->A)->bool) j Tv f
          (\t. FST (z t)) /\
        (Q:num->(real^2)view->(idx->idx)->(idx->B)->bool) j Tv f
          (\t. SND (z t))`;
    `kty:K->bool`; `lty:L->bool`] RH_BIRTH_CAN_PI) THEN
  ASM_SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RH_BIRTH_CAN_PROD; ETA_AX]);;
