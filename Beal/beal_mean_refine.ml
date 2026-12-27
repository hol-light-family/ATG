(* ========================================================================= *)
(* Refinements: for a family of mean spaces Y p j indexed by the points j of *)
(* a filter, an ultrafilter over the filter, spaces Z p of sample sequences  *)
(* and means on them such that null families of nonnegative functions vanish *)
(* along every sample sequence and the means on Z p are bounded by the       *)
(* limits of the means on Y p j.                                             *)
(*                                                                           *)
(*   beal_mean_space u X B         the sample sequences along which the      *)
(*                                 barrier B is eventually bounded           *)
(*   BEAL_MEAN_BARRIER             a mean on that space that is bounded by   *)
(*                                 the limits of the means on the X i, for   *)
(*                                 a null barrier B                          *)
(*   beal_mean_refinement fl Y m R validity of the tuple R:beal_mref         *)
(*   beal_mean_refinement_u R      the ultrafilter                           *)
(*   beal_mean_refinement_index R  the map from its index type I to J        *)
(*   beal_mean_refinement_z R      the spaces Z p (sets of the type variable *)
(*                                 ZT of beal_mref)                          *)
(*   beal_mean_refinement_pr R     the map of a sample to its terms          *)
(*   beal_mean_refinement_mean R   the means on the spaces Z p               *)
(*   BEAL_MEAN_EXISTS_REFINEMENT   refinements exist                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A family of spaces is a family of SETS of one HOL type W                *)
(*   (X:I->W->bool, Y:P->J->W->bool); a choice of a point in every X i is    *)
(*   x:I->W with !i. x i IN X i; a family of means is m:I->(W->real)->real   *)
(*   with !i. beal_mean (X i) (m i) (Beal/beal_mean_basic.ml).               *)
(* - The space of the sample sequences is the SET beal_mean_space u X B of   *)
(*   functions x:I->W (with x i IN X i for all i of I).                      *)
(* - A refinement is the tuple                                               *)
(*     R = (U,index,Z,pr,mean) : beal_mref                                   *)
(*   with the index type as the type variable I and the spaces Z p as sets   *)
(*   of the type variable ZT; beal_mean_refinement fl Y m R is the           *)
(*   conjunction of its conditions and of the typing of U, pr and mean.      *)
(* - An ultrafilter is a net with lib_ultrafilter, a filter is a net, not    *)
(*   trivial is ~trivial_limit; that the index map tends to fl is            *)
(*   lib_tendsto, and limits to &0 are written with --->                     *)
(*   (Tensor/lib_nets.ml).                                                   *)
(* - The typing hypotheses are explicit: lib_ultrafilter u, the means on     *)
(*   X i, on Y p j; every hypothesis on the values of a function is for all  *)
(*   x in the set.                                                           *)
(* - The curried product of two nets is beal_nets_curry fl gl                *)
(*   (Beal/beal_lib_nets.ml), a net on pairs defined for all nets.           *)
(* - BEAL_MEAN_EXISTS_REFINEMENT names the types that its proof builds: the  *)
(*   index type is beal_mref_ix = (P->J->W->real)#J, and Z p, the space      *)
(*   beal_mean_space u (\i. Y p (SND i)) (beal_mean_refine_b fl Y m p), is a *)
(*   set of ZT = beal_mref_ix->W. The index type also holds the pairs whose  *)
(*   first component is not in beal_mean_refine_d fl Y m; the conditions     *)
(*   hold for ALL indices, the ultrafilter contains the set of the pairs     *)
(*   whose first component is in beal_mean_refine_d fl Y m                   *)
(*   (BEAL_MEAN_REFINE_ULTRA), and the barrier functions                     *)
(*   beal_mean_refine_b fl Y m p i are \y. &0 at the other indices.          *)
(* Inputs: Beal/beal_mean_basic.ml (beal_mean, beal_mean_bdd);               *)
(* Beal/beal_mean_solve.ml (BEAL_MEAN_SOLVE, for the proof of                *)
(* BEAL_MEAN_BARRIER); Beal/beal_lib_nets.ml (beal_nets_curry, and for the   *)
(* proof of BEAL_MEAN_EXISTS_REFINEMENT beal_nets_at_top,                    *)
(* beal_nets_directed and their theorems); Tensor/lib_nets.ml through the    *)
(* prelude.                                                                  *)
(* For the proofs: for BEAL_MEAN_BARRIER the definition                      *)
(* beal_mean_refine_set u X m B with BEAL_MEAN_REFINE_SET, _SET_ZERO,        *)
(* _SET_ADD, BEAL_MEAN_REFINE_WITNESS; for BEAL_MEAN_EXISTS_REFINEMENT the   *)
(* definitions beal_mean_refine_q fl Y m p (the null families of             *)
(* nonnegative bounded functions), beal_mean_refine_d fl Y m (the product    *)
(* of these sets), beal_mean_refine_r Y (its order),                         *)
(* beal_mean_refine_b fl Y m p i (the barrier functions, with the default    *)
(* \y. &0 at the indices whose first component is not in the product) and    *)
(* the lemmas BEAL_MEAN_REFINE_Q, _Q_ZERO, _Q_ADD, _Q_MUL, _DIRECTED, _B,    *)
(* _ULTRA (the ultrafilter finer than the curried product), _CALM (the       *)
(* fifth condition of beal_mean_refinement for the refinement that is        *)
(* built).                                                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 33 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_nets.ml";;
needs "Beal/beal_mean_basic.ml";;
needs "Beal/beal_mean_solve.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The barrier.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The sample sequences along which the barrier B is eventually bounded *)
let beal_mean_space = new_definition
 `beal_mean_space (u:(I)net) (X:I->W->bool) (B:I->W->real) =
    {x:I->W | (!i. x i IN X i) /\ ?c. eventually (\i. B i (x i) <= c) u}`;;

(* The set of functions used in the proof of BEAL_MEAN_BARRIER *)
let beal_mean_refine_set = new_definition
 `beal_mean_refine_set (u:(I)net) (X:I->W->bool) (m:I->(W->real)->real)
                       (B:I->W->real) =
    {h:(I->W)->real |
       beal_mean_bdd (beal_mean_space u X B) h /\
       ?f c. (!i. beal_mean_bdd (X i) (f i)) /\
             (!i x. x IN X i ==> &0 <= f i x) /\
             eventually (\i. m i (f i) <= c) u /\
             (!z. z IN beal_mean_space u X B
                  ==> eventually (\i. c <= h z + f i (z i)) u)}`;;

let BEAL_MEAN_REFINE_SET = prove
 (`!(u:(I)net) (X:I->W->bool) m B h.
        h IN beal_mean_refine_set u X m B <=>
        beal_mean_bdd (beal_mean_space u X B) h /\
        ?f c. (!i. beal_mean_bdd (X i) (f i)) /\
              (!i x. x IN X i ==> &0 <= f i x) /\
              eventually (\i. m i (f i) <= c) u /\
              (!z. z IN beal_mean_space u X B
                   ==> eventually (\i. c <= h z + f i (z i)) u)`,
  REWRITE_TAC[beal_mean_refine_set; IN_ELIM_THM]);;

let BEAL_MEAN_REFINE_SET_ZERO = prove
 (`!(u:(I)net) (X:I->W->bool) m B.
        (!i. beal_mean (X i) (m i))
        ==> (\z. &0) IN beal_mean_refine_set u X m B`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_MEAN_REFINE_SET; BEAL_MEAN_BDD_CONST] THEN
  MAP_EVERY EXISTS_TAC [`(\i x. &0):I->W->real`; `&0`] THEN
  ASM_SMT_TAC[BEAL_MEAN_BDD_CONST; ALWAYS_EVENTUALLY; BEAL_MEAN_CONST]);;

let BEAL_MEAN_REFINE_SET_ADD = prove
 (`!(u:(I)net) (X:I->W->bool) m B h h'.
        (!i. beal_mean (X i) (m i)) /\
        h IN beal_mean_refine_set u X m B /\
        h' IN beal_mean_refine_set u X m B
        ==> (\z. h z + h' z) IN beal_mean_refine_set u X m B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_REFINE_SET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:I->W->real`
     (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f':I->W->real`
     (X_CHOOSE_THEN `c':real` STRIP_ASSUME_TAC))))) THEN
  ASM_SIMP_TAC[BEAL_MEAN_BDD_ADD] THEN
  MAP_EVERY EXISTS_TAC
   [`(\i x. f i x + f' i x):I->W->real`; `c + c':real`] THEN
  ASM_SIMP_TAC[REAL_LE_ADD] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_MEAN_BDD_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\i. (m:I->(W->real)->real) i (f i) <= c /\
                    m i (f' i) <= c'` THEN
    ASM_SMT_TAC[EVENTUALLY_AND; BEAL_MEAN_ADD];
    X_GEN_TAC `z:I->W` THEN DISCH_TAC THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    ASM_SMT_TAC[EVENTUALLY_AND]]);;

let BEAL_MEAN_REFINE_WITNESS = prove
 (`!(u:(I)net) (X:I->W->bool) m B h e.
        lib_ultrafilter u /\
        (!i. beal_mean (X i) (m i)) /\
        (!i. beal_mean_bdd (X i) (B i)) /\
        (!i x. x IN X i ==> &0 <= B i x) /\
        ((\i. m i (B i)) ---> &0) u /\
        h IN beal_mean_refine_set u X m B /\ &0 < e
        ==> ?z. z IN beal_mean_space u X B /\ &0 <= h z + e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_REFINE_SET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:I->W->real`
        (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC))) ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `!i. ?x. x IN (X:I->W->bool) i /\
            (f:I->W->real) i x + B i x <
            (m:I->(W->real)->real) i (f i) + m i (B i) + e / &2`
  MP_TAC THENL
   [X_GEN_TAC `i:I` THEN
    ASM_SMT_TAC[BEAL_MEAN_CONST_LE; BEAL_MEAN_BDD_ADD; BEAL_MEAN_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:I->W` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `eventually (\i. (f:I->W->real) i (x i) + B i (x i) <= c + e) (u:(I)net)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\i. (m:I->(W->real)->real) i (f i) <= c /\
                    abs(m i ((B:I->W->real) i) - &0) < e / &2` THEN
    ASM_REWRITE_TAC[EVENTUALLY_AND] THEN ASM_SMT_TAC[tendsto_real; REAL_HALF];
    ALL_TAC] THEN
  EXISTS_TAC `x:I->W` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_mean_space; IN_ELIM_THM] THEN
    EXISTS_TAC `c + e:real` THEN
    ASM_SMT_TAC[EVENTUALLY_MONO];
    ASM_SMT_TAC[EVENTUALLY_HAPPENS; EVENTUALLY_AND; lib_ultrafilter]]);;

let BEAL_MEAN_BARRIER = prove
 (`!(u:(I)net) (X:I->W->bool) m B.
        lib_ultrafilter u /\
        (!i. beal_mean (X i) (m i)) /\
        (!i. beal_mean_bdd (X i) (B i)) /\
        (!i x. x IN X i ==> &0 <= B i x) /\
        ((\i. m i (B i)) ---> &0) u
        ==> ?M. beal_mean (beal_mean_space u X B) M /\
                !f g. (!i. beal_mean_bdd (X i) (f i)) /\
                      (!i x. x IN X i ==> &0 <= f i x) /\
                      beal_mean_bdd (beal_mean_space u X B) g /\
                      (!z. z IN beal_mean_space u X B
                           ==> !e. &0 < e
                                   ==> eventually
                                         (\i. g z <= f i (z i) + e) u)
                      ==> !e. &0 < e
                              ==> eventually (\i. M g <= m i (f i) + e) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_mean_space (u:(I)net) (X:I->W->bool) B`;
                 `beal_mean_refine_set (u:(I)net) (X:I->W->bool) m B`]
    BEAL_MEAN_SOLVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `(\z. &0):(I->W)->real` THEN
      ASM_SIMP_TAC[BEAL_MEAN_REFINE_SET_ZERO];
      ASM_SMT_TAC[BEAL_MEAN_REFINE_SET_ADD];
      ASM_SMT_TAC[BEAL_MEAN_REFINE_WITNESS];
      SIMP_TAC[BEAL_MEAN_REFINE_SET]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:((I->W)->real)->real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `eventually (\i. (M:((I->W)->real)->real) g <=
                    (m:I->(W->real)->real) i (f i) + e) (u:(I)net)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\z. ((M:((I->W)->real)->real) g - e / &2) - g z) IN
    beal_mean_refine_set (u:(I)net) (X:I->W->bool) m B`
   (fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th))
  THENL
   [REWRITE_TAC[BEAL_MEAN_REFINE_SET] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_MEAN_BDD_SUB; BEAL_MEAN_BDD_CONST];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`f:I->W->real`; `(M:((I->W)->real)->real) g - e`] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; LIB_ULTRAFILTER_EVENTUALLY_NOT];
    FIRST_ASSUM(MP_TAC o ISPECL
      [`(\z. (M:((I->W)->real)->real) g - e / &2):(I->W)->real`;
                   `g:(I->W)->real`] o MATCH_MP BEAL_MEAN_SUB) THEN
    ASM_SMT_TAC[BEAL_MEAN_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* Refinements: the tuple R = (U,index,Z,pr,mean).                           *)
(* Type variables: I the index type, J the type of the filter, P the         *)
(* parameters, ZT the type of the samples (Z p is a set of ZT), W the type   *)
(* of the spaces Y p j.                                                      *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_mref",
 `:(I)net#(I->J)#(P->ZT->bool)#(P->ZT->I->W)#(P->(ZT->real)->real)`);;

let beal_mean_refinement_u = new_definition
 `beal_mean_refinement_u (R:beal_mref) = FST R`;;

let beal_mean_refinement_index = new_definition
 `beal_mean_refinement_index (R:beal_mref) = FST(SND R)`;;

let beal_mean_refinement_z = new_definition
 `beal_mean_refinement_z (R:beal_mref) = FST(SND(SND R))`;;

let beal_mean_refinement_pr = new_definition
 `beal_mean_refinement_pr (R:beal_mref) = FST(SND(SND(SND R)))`;;

let beal_mean_refinement_mean = new_definition
 `beal_mean_refinement_mean (R:beal_mref) = SND(SND(SND(SND R)))`;;

let beal_mean_refinement = new_definition
 `beal_mean_refinement (fl:(J)net) (Y:P->J->W->bool)
                       (m:P->J->(W->real)->real) (R:beal_mref) <=>
    lib_ultrafilter (beal_mean_refinement_u R) /\
    lib_tendsto (beal_mean_refinement_index R) (beal_mean_refinement_u R) fl /\
    (!p z i. z IN beal_mean_refinement_z R p
             ==> beal_mean_refinement_pr R p z i IN
                 Y p (beal_mean_refinement_index R i)) /\
    (!p. beal_mean (beal_mean_refinement_z R p)
                   (beal_mean_refinement_mean R p)) /\
    (!p z f. z IN beal_mean_refinement_z R p /\
             (!j. beal_mean_bdd (Y p j) (f j)) /\
             (!j y. y IN Y p j ==> &0 <= f j y) /\
             ((\j. m p j (f j)) ---> &0) fl
             ==> ((\i. f (beal_mean_refinement_index R i)
                         (beal_mean_refinement_pr R p z i)) ---> &0)
                 (beal_mean_refinement_u R)) /\
    (!p f g. (!i. beal_mean_bdd (Y p (beal_mean_refinement_index R i))
                                (f i)) /\
             (!i y. y IN Y p (beal_mean_refinement_index R i)
                    ==> &0 <= f i y) /\
             beal_mean_bdd (beal_mean_refinement_z R p) g /\
             (!z. z IN beal_mean_refinement_z R p
                  ==> !e. &0 < e
                          ==> eventually
                               (\i. g z <=
                                    f i (beal_mean_refinement_pr R p z i) + e)
                               (beal_mean_refinement_u R))
             ==> !e. &0 < e
                     ==> eventually
                          (\i. beal_mean_refinement_mean R p g <=
                               m p (beal_mean_refinement_index R i) (f i) + e)
                          (beal_mean_refinement_u R))`;;

(* ------------------------------------------------------------------------- *)
(* Existence.                                                                *)
(* ------------------------------------------------------------------------- *)

(* The index type that the proof of BEAL_MEAN_EXISTS_REFINEMENT builds *)
new_type_abbrev("beal_mref_ix",`:(P->J->W->real)#J`);;

(* The objects of the proof of BEAL_MEAN_EXISTS_REFINEMENT and their         *)
(* lemmas.                                                                   *)

(* the sets Q p: the null families of nonnegative bounded functions *)
let beal_mean_refine_q = new_definition
 `beal_mean_refine_q (fl:(J)net) (Y:P->J->W->bool)
                     (m:P->J->(W->real)->real) (p:P) =
    {q:J->W->real | (!j. beal_mean_bdd (Y p j) (q j)) /\
                    (!j y. y IN Y p j ==> &0 <= q j y) /\
                    ((\j. m p j (q j)) ---> &0) fl}`;;

(* the product of the Q p *)
let beal_mean_refine_d = new_definition
 `beal_mean_refine_d (fl:(J)net) (Y:P->J->W->bool)
                     (m:P->J->(W->real)->real) =
    {q:P->J->W->real | !p. q p IN beal_mean_refine_q fl Y m p}`;;

(* its order *)
let beal_mean_refine_r = new_definition
 `beal_mean_refine_r (Y:P->J->W->bool) (q:P->J->W->real) (q':P->J->W->real) <=>
    !p j y. y IN Y p j ==> q p j y <= q' p j y`;;

(* the barrier functions B p i, with the default \y. &0 at the indices       *)
(* whose first component is not in the product of the Q p                    *)
let beal_mean_refine_b = new_definition
 `beal_mean_refine_b (fl:(J)net) (Y:P->J->W->bool)
                     (m:P->J->(W->real)->real) (p:P) (i:beal_mref_ix) =
    if FST i IN beal_mean_refine_d fl Y m then FST i p (SND i)
    else (\y:W. &0)`;;

let BEAL_MEAN_REFINE_Q = prove
 (`!(fl:(J)net) (Y:P->J->W->bool) m p q.
        q IN beal_mean_refine_q fl Y m p <=>
        (!j. beal_mean_bdd (Y p j) (q j)) /\
        (!j y. y IN Y p j ==> &0 <= q j y) /\
        ((\j. m p j (q j)) ---> &0) fl`,
  REWRITE_TAC[beal_mean_refine_q; IN_ELIM_THM]);;

let BEAL_MEAN_REFINE_Q_ZERO = prove
 (`!(fl:(J)net) (Y:P->J->W->bool) m p.
        (!p j. beal_mean (Y p j) (m p j))
        ==> (\j y. &0) IN beal_mean_refine_q fl Y m p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BEAL_MEAN_REFINE_Q; BEAL_MEAN_BDD_CONST; REAL_LE_REFL] THEN
  SUBGOAL_THEN
   `(\j. (m:P->J->(W->real)->real) p j (\y. &0)) = (\j. &0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAN_CONST];
    REWRITE_TAC[REALLIM_CONST]]);;

let BEAL_MEAN_REFINE_Q_ADD = prove
 (`!(fl:(J)net) (Y:P->J->W->bool) m p q q'.
        (!p j. beal_mean (Y p j) (m p j)) /\
        q IN beal_mean_refine_q fl Y m p /\
        q' IN beal_mean_refine_q fl Y m p
        ==> (\j y. q j y + q' j y) IN beal_mean_refine_q fl Y m p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_REFINE_Q] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_MEAN_BDD_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `(\j. (m:P->J->(W->real)->real) p j (\y. q j y + q' j y)) =
      (\j. m p j (q j) + m p j (q' j))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[BEAL_MEAN_ADD];
      ASM_SMT_TAC[REALLIM_ADD]]]);;

let BEAL_MEAN_REFINE_Q_MUL = prove
 (`!(fl:(J)net) (Y:P->J->W->bool) m p a q.
        (!p j. beal_mean (Y p j) (m p j)) /\ &0 <= a /\
        q IN beal_mean_refine_q fl Y m p
        ==> (\j y. a * q j y) IN beal_mean_refine_q fl Y m p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MEAN_REFINE_Q] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC BEAL_MEAN_BDD_SMUL THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `(\j. (m:P->J->(W->real)->real) p j (\y. a * q j y)) =
      (\j. a * m p j (q j))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[BEAL_MEAN_MUL];
      ASM_SMT_TAC[REALLIM_LMUL]]]);;

let BEAL_MEAN_REFINE_DIRECTED = prove
 (`!(fl:(J)net) (Y:P->J->W->bool) m.
        (!p j. beal_mean (Y p j) (m p j))
        ==> beal_nets_directed (beal_mean_refine_d fl Y m)
                               (beal_mean_refine_r Y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_nets_directed; beal_mean_refine_r] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `(\p j y. &0):P->J->W->real` THEN
    ASM_SIMP_TAC[beal_mean_refine_d; IN_ELIM_THM; BEAL_MEAN_REFINE_Q_ZERO];
    MESON_TAC[REAL_LE_TRANS];
    MAP_EVERY X_GEN_TAC [`q:P->J->W->real`; `q':P->J->W->real`] THEN
    REWRITE_TAC[beal_mean_refine_d; IN_ELIM_THM] THEN STRIP_TAC THEN
    EXISTS_TAC `(\p j y. q p j y + q' p j y):P->J->W->real` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_MEAN_REFINE_Q_ADD];
      ASM_SMT_TAC[BEAL_MEAN_REFINE_Q];
      ASM_SMT_TAC[BEAL_MEAN_REFINE_Q]]]);;

(* the barrier functions are bounded and nonnegative at every index *)
let BEAL_MEAN_REFINE_B = prove
 (`!(fl:(J)net) (Y:P->J->W->bool) m p i.
        beal_mean_bdd (Y p (SND i)) (beal_mean_refine_b fl Y m p i) /\
        (!x. x IN Y p (SND i) ==> &0 <= beal_mean_refine_b fl Y m p i x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mean_refine_b] THEN
  COND_CASES_TAC THEN REWRITE_TAC[BEAL_MEAN_BDD_CONST; REAL_LE_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:P` o
    REWRITE_RULE[beal_mean_refine_d; IN_ELIM_THM]) THEN
  SIMP_TAC[BEAL_MEAN_REFINE_Q]);;

(* the ultrafilter: finer than the curried product of the order filter of    *)
(* the product of the Q p with fl                                            *)
let BEAL_MEAN_REFINE_ULTRA = prove
 (`!(fl:(J)net) (Y:P->J->W->bool) (m:P->J->(W->real)->real).
        ~trivial_limit fl /\ (!p j. beal_mean (Y p j) (m p j))
        ==> ?u:(beal_mref_ix)net.
                lib_ultrafilter u /\
                (!s. eventually s fl ==> eventually (\i. s (SND i)) u) /\
                eventually (\i. FST i IN beal_mean_refine_d fl Y m) u /\
                (!q. q IN beal_mean_refine_d fl Y m
                     ==> eventually
                          (\i. beal_mean_refine_r Y q (FST i)) u) /\
                (!p. ((\i. m p (SND i) (beal_mean_refine_b fl Y m p i))
                      ---> &0) u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `fl:(J)net` o
    MATCH_MP BEAL_MEAN_REFINE_DIRECTED) THEN
  ABBREV_TAC `d = beal_mean_refine_d (fl:(J)net) (Y:P->J->W->bool) m` THEN
  ABBREV_TAC `r = beal_mean_refine_r (Y:P->J->W->bool)` THEN
  MP_TAC(ISPEC
   `beal_nets_curry (beal_nets_at_top (d:(P->J->W->real)->bool) r)
                    (fl:(J)net)` LIB_ULTRAFILTER_EXISTS) THEN
  ASM_SIMP_TAC[BEAL_NETS_TRIVIAL_LIMIT_CURRY; BEAL_NETS_TRIVIAL_LIMIT_AT_TOP;
    lib_tendsto; ETA_AX; BEAL_NETS_EVENTUALLY_CURRY] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:(beal_mref_ix)net` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ALWAYS_EVENTUALLY; ETA_AX];
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_NETS_EVENTUALLY_IN_AT_TOP;
      ALWAYS_EVENTUALLY];
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_NETS_EVENTUALLY_GE_AT_TOP;
      ALWAYS_EVENTUALLY];
    X_GEN_TAC `p:P` THEN REWRITE_TAC[tendsto_real] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\a:P->J->W->real. a IN d` THEN
    REWRITE_TAC[BEAL_NETS_EVENTUALLY_IN_AT_TOP] THEN
    X_GEN_TAC `a:P->J->W->real` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[beal_mean_refine_b] THEN
    UNDISCH_TAC `(a:P->J->W->real) IN d` THEN EXPAND_TAC "d" THEN
    REWRITE_TAC[beal_mean_refine_d; IN_ELIM_THM] THEN
    ASM_SMT_TAC[BEAL_MEAN_REFINE_Q; tendsto_real]]);;

(* The fifth condition of beal_mean_refinement (null families vanish along   *)
(* every sample sequence) for the refinement that the proof of               *)
(* BEAL_MEAN_EXISTS_REFINEMENT builds                                        *)
let BEAL_MEAN_REFINE_CALM = prove
 (`!(fl:(J)net) (Y:P->J->W->bool) m (u:(beal_mref_ix)net) p z f.
        (!p j. beal_mean (Y p j) (m p j)) /\
        eventually (\i. FST i IN beal_mean_refine_d fl Y m) u /\
        (!q. q IN beal_mean_refine_d fl Y m
             ==> eventually (\i. beal_mean_refine_r Y q (FST i)) u) /\
        z IN beal_mean_space u (\i. Y p (SND i)) (beal_mean_refine_b fl Y m p) /\
        (!j. beal_mean_bdd (Y p j) (f j)) /\
        (!j y. y IN Y p j ==> &0 <= f j y) /\
        ((\j. m p j (f j)) ---> &0) fl
        ==> ((\i. f (SND i) (z i)) ---> &0) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_mean_space; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c:real`))
     STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[tendsto_real] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `a = (abs c + &1) / e` THEN
  SUBGOAL_THEN `&0 < a /\ c < a * e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p'. if p' = p then (\j y. a * (f:J->W->real) j y) else (\j y. &0)) IN
    beal_mean_refine_d (fl:(J)net) (Y:P->J->W->bool) m`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_mean_refine_d; IN_ELIM_THM] THEN
   ASM_SMT_TAC[BEAL_MEAN_REFINE_Q_ZERO; BEAL_MEAN_REFINE_Q_MUL;
     BEAL_MEAN_REFINE_Q];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN
  EXISTS_TAC
   `\i:beal_mref_ix.
        FST i IN beal_mean_refine_d (fl:(J)net) (Y:P->J->W->bool) m /\
        beal_mean_refine_r Y
         (\p'. if p' = p then (\j y. a * (f:J->W->real) j y) else (\j y. &0))
         (FST i) /\
        beal_mean_refine_b fl Y m p i ((z:beal_mref_ix->W) i) <= c` THEN
  ASM_REWRITE_TAC[EVENTUALLY_AND] THEN
  X_GEN_TAC `i:beal_mref_ix` THEN REWRITE_TAC[beal_mean_refine_r] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (MP_TAC o SPECL [`p:P`; `SND(i:beal_mref_ix)`;
                    `(z:beal_mref_ix->W) i`]) MP_TAC)) THEN
  ASM_REWRITE_TAC[beal_mean_refine_b] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `a * (f:J->W->real) (SND(i:beal_mref_ix)) (z i) < a * e`
  MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_LMUL_EQ]);;

let BEAL_MEAN_EXISTS_REFINEMENT = prove
 (`!(fl:(J)net) (Y:P->J->W->bool) (m:P->J->(W->real)->real).
        ~trivial_limit fl /\ (!p j. beal_mean (Y p j) (m p j))
        ==> ?R:(beal_mref_ix)net#(beal_mref_ix->J)#
               (P->(beal_mref_ix->W)->bool)#
               (P->(beal_mref_ix->W)->beal_mref_ix->W)#
               (P->((beal_mref_ix->W)->real)->real).
              beal_mean_refinement fl Y m R`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_MEAN_REFINE_ULTRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(beal_mref_ix)net` STRIP_ASSUME_TAC) THEN
  MP_TAC(GEN `p:P` (ISPECL
   [`u:(beal_mref_ix)net`;
    `\i:beal_mref_ix. (Y:P->J->W->bool) p (SND i)`;
    `\i:beal_mref_ix. (m:P->J->(W->real)->real) p (SND i)`;
    `beal_mean_refine_b (fl:(J)net) (Y:P->J->W->bool) m p`]
   BEAL_MEAN_BARRIER)) THEN
  ASM_REWRITE_TAC[BEAL_MEAN_REFINE_B; SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:P->((beal_mref_ix->W)->real)->real`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `((u:(beal_mref_ix)net),
     (SND:beal_mref_ix->J),
     (\p:P. beal_mean_space (u:(beal_mref_ix)net)
              (\i. (Y:P->J->W->bool) p (SND i))
              (beal_mean_refine_b (fl:(J)net) Y m p)),
     (\(p:P) (z:beal_mref_ix->W). z),
     (M:P->((beal_mref_ix->W)->real)->real))` THEN
  ASM_REWRITE_TAC[beal_mean_refinement; beal_mean_refinement_u;
    beal_mean_refinement_index; beal_mean_refinement_z; beal_mean_refinement_pr;
    beal_mean_refinement_mean] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[lib_tendsto];
    SIMP_TAC[beal_mean_space; IN_ELIM_THM];
    ASM_SMT_TAC[BEAL_MEAN_REFINE_CALM]]);;

type_invention_error := false;;
