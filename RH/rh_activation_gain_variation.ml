(* ========================================================================= *)
(* Turning pressure drops into a bound: the activation penalty bound         *)
(* (RH_ACTIVATION_GAIN_PENALTY_BOUND) for a cost B of the intercept          *)
(* perturbations that is monotone and convex along the common diagonal       *)
(* direction.                                                                *)
(*                                                                           *)
(* Encoding. The index set of the intercepts is a finite set J:J->bool;      *)
(* points of the perturbation space are functions x:J->real whose values     *)
(* outside J are irrelevant, and the pointwise order and the lowering x - t  *)
(* are tested on J. The perturbation region (a set of points) is Om, B and   *)
(* C are B:(J->real)->real and C:(J->real)->real->real. Convexity for        *)
(* t >= 0 is real_convex_on the set of t with 0 <= t. That Om is a           *)
(* neighbourhood of 0 is: for some r > 0, every x with abs(x i) < r on J     *)
(* lies in Om. The places are a finite set V:V->bool with weights w and      *)
(* directions a:V->J->real; the sums over the places are sum V.              *)
(*                                                                           *)
(* Notes on RH_ACTIVATION_GAIN_PENALTY_BOUND.                                *)
(* - The weights are nonnegative (0 <= w v for v in V). Where the theorem    *)
(*   is used (RH/rh_activation_gain_global.ml and                            *)
(*   RH/erh_activation_gain_global.ml) the weights are place weights, which  *)
(*   are positive.                                                           *)
(* - The product-formula comparison (the last hypothesis) is uniform: for    *)
(*   every x in Om and every c > 0 such that all the steps x - c a v lie in  *)
(*   Om, with no threshold on c that depends on x. The files that use the    *)
(*   theorem derive exactly this uniform form.                               *)
(* With these two conditions the proof is elementary (iterating the          *)
(* comparison as a Markov operator, with a second-moment estimate) and       *)
(* needs no Rademacher theorem on a space of functions on a finite set       *)
(* (RADEMACHER of Multivariate/measure.ml is for real^N).                    *)
(* - rh_activation_gain_lowering is the conjunction of three conditions: B   *)
(*   is monotone on Om, C x is convex, and C x t agrees with B y, where y    *)
(*   is tested by y i = x i - t on J.                                        *)
(* The proof goes through helper lemmas: the RH_ACTIVATION_GAIN_WALK_...     *)
(* lemmas, RH_ACTIVATION_GAIN_LE_EPS, _POS_PART_SQUARE, _DIAGONAL_LIPSCHITZ, *)
(* _DRIFT, _FINITE_BOUND and _SMALL.                                         *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cost conditions: rh_activation_gain_lowering J Om B C.                *)
(* ------------------------------------------------------------------------- *)

let rh_activation_gain_lowering = new_definition
 `rh_activation_gain_lowering (J:J->bool) (Om:(J->real)->bool)
                              (B:(J->real)->real) (C:(J->real)->real->real) <=>
        (!x y. x IN Om /\ y IN Om /\ (!i. i IN J ==> x i <= y i)
               ==> B x <= B y) /\
        (!x. x IN Om ==> (C x) real_convex_on {t | &0 <= t}) /\
        (!x y t. x IN Om /\ y IN Om /\ &0 <= t /\
                 (!i. i IN J ==> y i = x i - t)
                 ==> C x t = B y)`;;

(* ------------------------------------------------------------------------- *)
(* Helper lemmas. E k f x is the expectation of f after k steps x + s v      *)
(* chosen with probabilities p v (RH_ACTIVATION_GAIN_WALK_EXISTS); it is     *)
(* linear and monotone, and its second moment is explicit.                   *)
(* RH_ACTIVATION_GAIN_DIAGONAL_LIPSCHITZ bounds B along the diagonal by      *)
(* convexity of C; RH_ACTIVATION_GAIN_DRIFT iterates the comparison along    *)
(* the walk.                                                                 *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_GAIN_WALK_EXISTS = prove
 (`!(V:V->bool) (p:V->real) (s:V->J->real).
        ?E. (!f x. E 0 f x = f x) /\
            (!k f x. E (SUC k) f x =
                     sum V (\v. p v * E k f (\i. x i + s v i)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\f:(J->real)->real. f`;
                 `\(Ek:((J->real)->real)->(J->real)->real) (n:num)
                    (f:(J->real)->real) (x:J->real).
                    sum V (\v. (p:V->real) v *
                               Ek f (\i. x i + (s:V->J->real) v i))`]
        num_RECURSION) THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

let RH_ACTIVATION_GAIN_WALK_AFFINE = prove
 (`!(V:V->bool) (p:V->real) (s:V->J->real) E.
        FINITE V /\ sum V p = &1 /\
        (!f x. E 0 f x = f x) /\
        (!k f x. E (SUC k) f x = sum V (\v. p v * E k f (\i. x i + s v i)))
        ==> !k a b f x. E k (\y. a + b * f y) x = a + b * E k f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `a * sum V (p:V->real) +
    b * sum V (\v. p v * (E:num->((J->real)->real)->(J->real)->real) k f
                           (\i. (x:J->real) i + (s:V->J->real) v i))` THEN
  ASM_SMT_TAC[SUM_LMUL; SUM_ADD; SUM_EQ]);;

let RH_ACTIVATION_GAIN_WALK_SUM = prove
 (`!(V:V->bool) (p:V->real) (s:V->J->real) E (Q:K->bool).
        FINITE V /\ FINITE Q /\
        (!f x. E 0 f x = f x) /\
        (!k f x. E (SUC k) f x = sum V (\v. p v * E k f (\i. x i + s v i)))
        ==> !k f x. E k (\y. sum Q (\q. f q y)) x = sum Q (\q. E k (f q) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  SIMP_TAC[GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[]);;

let RH_ACTIVATION_GAIN_WALK_MONO = prove
 (`!(J:J->bool) (V:V->bool) (p:V->real) (s:V->J->real) E h.
        FINITE V /\ (!v. v IN V ==> &0 <= p v) /\
        (!v i. v IN V /\ i IN J ==> abs(s v i) <= h) /\
        (!f x. E 0 f x = f x) /\
        (!k f x. E (SUC k) f x = sum V (\v. p v * E k f (\i. x i + s v i)))
        ==> !k f g x.
              (!y. (!i. i IN J ==> abs(y i - x i) <= &k * h) ==> f y <= g y)
              ==> E k f x <= E k g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUM_LE; REAL_LE_LMUL]);;

let RH_ACTIVATION_GAIN_WALK_SQUARE = prove
 (`!(V:V->bool) (p:V->real) (s:V->J->real) E.
        FINITE V /\ sum V p = &1 /\
        (!f x. E 0 f x = f x) /\
        (!k f x. E (SUC k) f x = sum V (\v. p v * E k f (\i. x i + s v i)))
        ==> !i k x z. E k (\y. (y i - z) pow 2) x =
                    (x i + &k * sum V (\v. p v * s v i) - z) pow 2 +
                    &k * sum V (\v. p v *
                                    (s v i - sum V (\v. p v * s v i)) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:J` THEN
  ABBREV_TAC `mu = sum V (\v. (p:V->real) v * (s:V->J->real) v i)` THEN
  ABBREV_TAC `q2 = sum V (\v. (p:V->real) v * (s:V->J->real) v i pow 2)` THEN
  SUBGOAL_THEN
   `sum V (\v. (p:V->real) v * ((s:V->J->real) v i - mu) pow 2) = q2 - mu pow 2`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `sum V (\v. (p:V->real) v * (s:V->J->real) v i pow 2) +
      --(&2 * mu) * sum V (\v. p v * s v i) + mu pow 2 * sum V p` THEN
    ASM_SMT_TAC[SUM_LMUL; SUM_ADD; SUM_EQ];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `((x i + &k * mu - z) pow 2 + &k * (q2 - mu pow 2)) * sum V (p:V->real) +
    (&2 * (x i + &k * mu - z)) * sum V (\v. p v * (s:V->J->real) v i) +
    sum V (\v. p v * s v i pow 2)` THEN
  ASM_SMT_TAC[SUM_LMUL; SUM_ADD; SUM_EQ]);;

let RH_ACTIVATION_GAIN_WALK_ITER = prove
 (`!(J:J->bool) (V:V->bool) (p:V->real) (s:V->J->real) E
    (B:(J->real)->real) h e.
        FINITE V /\ (!v. v IN V ==> &0 <= p v) /\ sum V p = &1 /\
        &0 <= h /\ (!v i. v IN V /\ i IN J ==> abs(s v i) <= h) /\
        (!f x. E 0 f x = f x) /\
        (!k f x. E (SUC k) f x = sum V (\v. p v * E k f (\i. x i + s v i)))
        ==> !k x. (!y. (!i. i IN J ==> abs(y i - x i) <= &k * h)
                       ==> B y <= sum V (\v. p v * B (\i. y i + s v i)) + e)
                  ==> B x <= E k B x + &k * e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_LE_REFL] THEN
  X_GEN_TAC `x:J->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum V (\v. (p:V->real) v * (B:(J->real)->real)
                 (\i. (x:J->real) i + (s:V->J->real) v i)) + e` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    MATCH_MP_TAC(REAL_ARITH
     `b <= c + k * e ==> b + e <= c + (k + &1) * e`)] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum V (\v. (p:V->real) v *
               ((E:num->((J->real)->real)->(J->real)->real) k B
                  (\i. (x:J->real) i + (s:V->J->real) v i) + &k * e))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE; REAL_LE_LMUL];
    ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD; SUM_RMUL; REAL_MUL_LID;
      REAL_LE_REFL]]);;

let RH_ACTIVATION_GAIN_LE_EPS = prove
 (`!x y k. &0 <= k /\ (!e. &0 < e ==> x <= y + k * e) ==> x <= y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x - y) / (k + &1)`) THEN
  SUBGOAL_THEN `&0 < (x - y) / (k + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `k * (x - y) / (k + &1) = (x - y) - (x - y) / (k + &1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `&0 <= k ==> k * (x - y) / (k + &1) = (x - y) - (x - y) / (k + &1)`) THEN
    ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

let RH_ACTIVATION_GAIN_POS_PART_SQUARE = prove
 (`!z e. &0 < e ==> max (&0) z <= e + inv(&4 * e) * z pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= inv(&4 * e) * z pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_LE_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `z - e <= inv(&4 * e) * z pow 2` MP_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[GSYM real_div;
      REAL_LE_RDIV_EQ; REAL_ARITH `&0 < e ==> &0 < &4 * e`] THEN
    MP_TAC(SPEC `z - &2 * e` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let RH_ACTIVATION_GAIN_DIAGONAL_LIPSCHITZ = prove
 (`!(J:J->bool) Om B C r.
        rh_activation_gain_lowering J Om B C /\ &0 < r /\
        (!x. (!i. i IN J ==> abs(x i) < r) ==> x IN Om)
        ==> ?L. &0 <= L /\
                !u1 u2. --(r / &4) <= u1 /\ u1 <= u2 /\ u2 <= r / &4
                        ==> B (\i:J. u2) - B (\i. u1) <= L * (u2 - u1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_activation_gain_lowering] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!u t. abs u <= r / &2 /\ t = r / &2 - u
          ==> (B:(J->real)->real) (\i. u) = C (\i:J. r / &2) t`
  (LABEL_TAC "BC") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(C:(J->real)->real->real) (\i. r / &2) real_convex_on {t | &0 <= t}`
  MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "LS" (REWRITE_RULE[REAL_CONVEX_ON_LEFT_SECANT_MUL] th) THEN
    LABEL_TAC "RS" (REWRITE_RULE[REAL_CONVEX_ON_RIGHT_SECANT_MUL] th)) THEN
  EXISTS_TAC
   `((B:(J->real)->real) (\i. r / &2) - B (\i. r / &4)) / (r / &4)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `g = (C:(J->real)->real->real) (\i. r / &2)` THEN
  SUBGOAL_THEN
   `(B:(J->real)->real) (\i. r / &2) = g (&0) /\
    B (\i. r / &4) = g (r / &4) /\
    B (\i. u1) = g (r / &2 - u1) /\ B (\i. u2) = g (r / &2 - u2)`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REPEAT CONJ_TAC THEN USE_THEN "BC" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "LS" (MP_TAC o SPECL [`&0`; `r / &2 - u1`; `r / &4`]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_REAL_SEGMENT] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  USE_THEN "RS" (MP_TAC o SPECL [`&0`; `r / &2 - u1`; `r / &2 - u2`]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_REAL_SEGMENT] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `abs(r / &2 - u1 - &0) = r / &2 - u1 /\ abs(r / &4 - &0) = r / &4 /\
    abs(r / &2 - u1 - (r / &2 - u2)) = u2 - u1`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (r / &2 - u1) *
          ((g(&0) - g(r / &4)) * (u2 - u1) -
           (g(r / &2 - u2) - g(r / &2 - u1)) * (r / &4))`
  MP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `!p1 p2. &0 <= p1 /\ &0 <= p2 /\ x = p1 + p2 ==> &0 <= x`) THEN
    EXISTS_TAC
     `((g(r / &2 - u1) - g(&0)) * (r / &4) -
       (g(r / &4) - g(&0)) * (r / &2 - u1)) * (u2 - u1)` THEN
    EXISTS_TAC
     `((g(r / &2 - u1) - g(r / &2 - u2)) * (r / &2 - u1) -
       (g(r / &2 - u1) - g(&0)) * (u2 - u1)) * (r / &4)` THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r / &2 - u1` (fun th -> REWRITE_TAC[MATCH_MP
    (CONJUNCT1 REAL_LE_MUL_EQ) th]) THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `r / &4` THEN
  SUBGOAL_THEN
   `((g(&0) - g(r / &4)) / (r / &4) * (u2 - u1)) * (r / &4) =
    (g(&0) - g(r / &4)) * (u2 - u1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `&0 < r ==> (a / (r / &4) * d) * (r / &4) = a * d`) THEN
    ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

let RH_ACTIVATION_GAIN_DRIFT = prove
 (`!(J:J->bool) (Om:(J->real)->bool) (B:(J->real)->real) (V:V->bool)
    (p:V->real) (a:V->J->real) r L K1 fee surplus U hz.
        FINITE J /\ FINITE V /\
        (!v. v IN V ==> &0 <= p v) /\ sum V p = &1 /\
        (!x y. x IN Om /\ y IN Om /\ (!i. i IN J ==> x i <= y i)
               ==> B x <= B y) /\
        &0 < r /\ (!x. (!i. i IN J ==> abs(x i) < r) ==> x IN Om) /\
        &0 <= L /\
        (!u1 u2. --(r / &4) <= u1 /\ u1 <= u2 /\ u2 <= r / &4
                 ==> B (\i. u2) - B (\i. u1) <= L * (u2 - u1)) /\
        &0 <= K1 /\ (!v i. v IN V /\ i IN J ==> abs(fee - a v i) <= K1) /\
        &0 <= surplus /\
        (!i. i IN J ==> fee + surplus <= sum V (\v. p v * a v i)) /\
        (!c y. &0 < c /\ (!i. i IN J ==> abs(y i) + c * K1 < r)
               ==> B y <= sum V (\v. p v * B (\i. y i + c * (fee - a v i))) +
                          c * U) /\
        &0 < hz /\ hz * surplus <= r / &4 /\
        &(CARD J) * (hz * K1 + hz * surplus) <= r / &4 /\ &2 * hz * K1 < r
        ==> B (\i. &0) - B (\i. --(hz * surplus)) <= hz * U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `dr = hz * surplus` THEN
  SUBGOAL_THEN `&0 <= dr /\ &0 <= hz * K1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_ACTIVATION_GAIN_LE_EPS THEN
  EXISTS_TAC `L * &(CARD(J:J->bool)) + &1` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `eps:real` THEN DISCH_TAC THEN
  ABBREV_TAC `S = sum J (\i. sum V (\v. (p:V->real) v *
                  (sum V (\v. p v * (a:V->J->real) v i) - a v i) pow 2))` THEN
  MP_TAC(SPEC `L * hz pow 2 * S / (&4 * eps pow 2) + &1` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `&0 <= L * hz pow 2 * S / (&4 * eps pow 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_LE_DIV; SUM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `c = hz / &n` THEN
  SUBGOAL_THEN `&0 < c /\ c <= hz /\ &n * c = hz` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= hz * (n - &1) ==> hz <= hz * n`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_DIV_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `s = \(v:V) (i:J). c * (fee - (a:V->J->real) v i)` THEN
  SUBGOAL_THEN `!v i. (s:V->J->real) v i = c * (fee - a v i)`
  (LABEL_TAC "SV") THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_WALK_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `E:num->((J->real)->real)->(J->real)->real`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. sum V (\v. (p:V->real) v * (s:V->J->real) v i) =
                    c * fee - c * sum V (\v. p v * (a:V->J->real) v i)`
  (LABEL_TAC "MU") THENL
   [GEN_TAC THEN USE_THEN "SV" (fun th -> REWRITE_TAC[th]) THEN
    TRANS_TAC EQ_TRANS
     `sum V (\v. (c * fee) * (p:V->real) v -
                 c * (p v * (a:V->J->real) v i))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUM_EQ];
      ASM_SIMP_TAC[SUM_SUB; SUM_LMUL; REAL_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN J ==> &n * sum V (\v. (p:V->real) v * (s:V->J->real) v i) <= --dr`
  (LABEL_TAC "NU") THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    USE_THEN "MU" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[REAL_ARITH `n * (c * f - c * a) = (n * c) * (f - a)`] THEN
    EXPAND_TAC "dr" THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= hz * (a - f - s) ==> hz * (f - a) <= --(hz * s)`) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. &n * sum V (\v. (p:V->real) v *
                        ((s:V->J->real) v i - sum V (\v. p v * s v i)) pow 2) =
        hz * c * sum V (\v. p v * (sum V (\v. p v * (a:V->J->real) v i) -
                                   a v i) pow 2)`
  (LABEL_TAC "VAR") THENL
   [GEN_TAC THEN USE_THEN "MU" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "SV" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[SUM_EQ; SUM_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n * c * K1 = hz * K1 /\ c * K1 <= hz * K1 /\ &0 <= c * K1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v i. v IN V /\ i IN J ==> abs((s:V->J->real) v i) <= c * K1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "SV" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < c ==> abs c = c`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:J->bool`; `V:V->bool`; `p:V->real`; `s:V->J->real`;
                 `E:num->((J->real)->real)->(J->real)->real`;
                 `B:(J->real)->real`; `c * K1`; `c * U`]
    RH_ACTIVATION_GAIN_WALK_ITER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `\i:J. &0`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:J->real` THEN ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
    DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`J:J->bool`; `V:V->bool`; `p:V->real`; `s:V->J->real`;
                 `E:num->((J->real)->real)->(J->real)->real`; `c * K1`]
    RH_ACTIVATION_GAIN_WALK_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`n:num`; `B:(J->real)->real`;
    `\y:J->real. (B:(J->real)->real) (\i:J. --dr) +
                 L * sum J (\i. eps + inv(&4 * eps) *
                   (y i - &n * sum V (\v. (p:V->real) v * (s:V->J->real) v i))
                   pow 2)`;
    `\i:J. &0`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:J->real` THEN REWRITE_TAC[REAL_SUB_RZERO;
      ASSUME `&n * c * K1 = hz * K1`] THEN DISCH_TAC THEN
    ABBREV_TAC `u = --dr + sum J (\i. max (&0) ((y:J->real) i + dr))` THEN
    SUBGOAL_THEN `&0 <= sum J (\i. max (&0) ((y:J->real) i + dr)) /\
                  sum J (\i. max (&0) ((y:J->real) i + dr)) <=
                  &(CARD(J:J->bool)) * (hz * K1 + dr)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUM_POS_LE; SUM_BOUND];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:J->real) IN Om /\ (\i:J. u) IN Om /\ (\i:J. --dr) IN Om`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(B:(J->real)->real) (\i. u)` THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\i. max (&0) ((y:J->real) i + dr)`;
                     `sum J (\i. max (&0) ((y:J->real) i + dr))`; `J:J->bool`]
        SUM_POS_BOUND) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `(B:(J->real)->real) (\i. --dr) + L * (u - --dr)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> b + x <= b + y`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `!s. --dr + s = u /\ s <= t ==> u - --dr <= t`) THEN
    EXISTS_TAC `sum J (\i. max (&0) ((y:J->real) i + dr))` THEN
    ASM_SMT_TAC[SUM_LE; RH_ACTIVATION_GAIN_POS_PART_SQUARE];
    DISCH_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_WALK_AFFINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "AFF")] THEN
  MP_TAC(ISPECL [`V:V->bool`; `p:V->real`; `s:V->J->real`;
                 `E:num->((J->real)->real)->(J->real)->real`; `J:J->bool`]
    RH_ACTIVATION_GAIN_WALK_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "WS")] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_WALK_SQUARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "SQ")] THEN
  SUBGOAL_THEN
   `E n (\y. (B:(J->real)->real) (\i:J. --dr) +
             L * sum J (\i. eps + inv (&4 * eps) *
               (y i - &n * sum V (\v. (p:V->real) v * (s:V->J->real) v i))
               pow 2)) (\i:J. &0) =
    B (\i. --dr) +
    L * sum J (\i. eps + inv(&4 * eps) *
          (&n * sum V (\v. p v * (s v i - sum V (\v. p v * s v i)) pow 2)))`
  ASSUME_TAC THENL
   [USE_THEN "AFF" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "WS" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "AFF" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "SQ" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[REAL_SUB_REFL; REAL_ADD_LID; REAL_ARITH `&0 pow 2 = &0`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum J (\i. eps + inv(&4 * eps) *
          (&n * sum V (\v. (p:V->real) v *
               ((s:V->J->real) v i - sum V (\v. p v * s v i)) pow 2))) =
    &(CARD(J:J->bool)) * eps + inv(&4 * eps) * (hz * c * S)`
  ASSUME_TAC THENL
   [USE_THEN "VAR" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[SUM_ADD; SUM_CONST; SUM_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `L * (inv(&4 * eps) * (hz * c * S)) <= eps` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `L * (inv(&4 * eps) * (hz * c * S)) =
      ((L * hz pow 2 * S / (&4 * eps pow 2)) * eps) / &n`
    SUBST1_TAC THENL
     [EXPAND_TAC "c" THEN
      MAP_EVERY UNDISCH_TAC [`&0 < eps`; `&0 < &n`] THEN CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&n * c * U = hz * U` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_MUL_ASSOC]; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_ACTIVATION_GAIN_FINITE_BOUND = prove
 (`!(V:V->bool) (J:J->bool) (f:V->J->real).
        FINITE V /\ FINITE J
        ==> ?K. &0 <= K /\ !v i. v IN V /\ i IN J ==> abs(f v i) <= K`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `sum V (\v. sum J (\i. abs((f:V->J->real) v i)))` THEN
  ASM_SMT_TAC[SUM_POS_LE; SUM_POS_BOUND]);;

let RH_ACTIVATION_GAIN_SMALL = prove
 (`!A R. &0 <= A /\ &0 < R ==> ?h. &0 < h /\ h * A < R`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `R / (A + &1)` THEN
  SUBGOAL_THEN `&0 < A + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  SUBGOAL_THEN `R / (A + &1) * A = (R * A) / (A + &1)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The penalty bound.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_GAIN_PENALTY_BOUND = prove
 (`!(J:J->bool) Om B C (V:V->bool) (w:V->real) (a:V->J->real)
    peak fee surplus U b base M.
        FINITE J /\ rh_activation_gain_lowering J Om B C /\
        (?r. &0 < r /\ !x. (!i. i IN J ==> abs(x i) < r) ==> x IN Om) /\
        &0 < peak /\
        (!x. x IN Om ==> C x peak <= base) /\
        (!x. x IN Om ==> b <= B x) /\
        &0 <= fee /\ &0 <= surplus /\
        FINITE V /\ (!v. v IN V ==> &0 <= w v) /\
        sum V w = M /\ &0 < M /\
        (!i. i IN J ==> fee + surplus <= sum V (\v. w v * a v i)) /\
        (!x c. x IN Om /\ &0 < c /\
               (!v. v IN V ==> (\i. x i - c * a v i) IN Om)
               ==> M * C x (c / M * fee) <=
                   sum V (\v. w v * B (\i. x i - c * a v i)) + c * U)
        ==> surplus * (b - base) <= peak * U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `rh_activation_gain_lowering (J:J->bool) Om B C`) THEN
  REWRITE_TAC[rh_activation_gain_lowering] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_GAIN_DIAGONAL_LIPSCHITZ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`V:V->bool`; `J:J->bool`; `a:V->J->real`]
    RH_ACTIVATION_GAIN_FINITE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 <= fee / M /\ &0 <= surplus / M` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `K1 = fee / M + K` THEN
  MP_TAC(ISPECL
   [`surplus / M + &(CARD(J:J->bool)) * (K1 + surplus / M) + &2 * K1`;
    `min (r / &4) peak`] RH_ACTIVATION_GAIN_SMALL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    DISCH_THEN(X_CHOOSE_THEN `hz:real` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `&0 <= K1 /\ &0 <= &(CARD(J:J->bool)) * (K1 + surplus / M)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hz * (surplus / M) <=
    hz * (surplus / M + &(CARD(J:J->bool)) * (K1 + surplus / M) + &2 * K1) /\
    hz * (&(CARD(J:J->bool)) * (K1 + surplus / M)) <=
    hz * (surplus / M + &(CARD(J:J->bool)) * (K1 + surplus / M) + &2 * K1) /\
    hz * (&2 * K1) <=
    hz * (surplus / M + &(CARD(J:J->bool)) * (K1 + surplus / M) + &2 * K1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hz * (surplus / M) <= r / &4 /\
    &(CARD(J:J->bool)) * (hz * K1 + hz * (surplus / M)) <= r / &4 /\
    &2 * hz * K1 < r /\ hz * (surplus / M) <= peak`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:J->bool`; `Om:(J->real)->bool`; `B:(J->real)->real`;
                 `V:V->bool`; `\v:V. (w:V->real) v / M`; `a:V->J->real`;
                 `r:real`; `L:real`; `K1:real`; `fee / M`; `surplus / M`;
                 `U / M`; `hz:real`] RH_ACTIVATION_GAIN_DRIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV];
      ASM_SIMP_TAC[real_div; SUM_RMUL; REAL_MUL_RINV; REAL_LT_IMP_NZ];
      ASM_SMT_TAC[];
      X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      SUBGOAL_THEN `sum V (\v. (w:V->real) v / M * (a:V->J->real) v i) =
                    sum V (\v. w v * a v i) * inv M` SUBST1_TAC THENL
       [ASM_SMT_TAC[SUM_RMUL; SUM_EQ];
        ALL_TAC] THEN
      ASM_SMT_TAC[real_div; REAL_ADD_RDISTRIB; REAL_LE_RMUL; REAL_LE_INV_EQ];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `c / M * fee = c * (fee / M)` ASSUME_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= c * (fee / M) /\ c * (fee / M) <= c * K1`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v i. v IN V /\ i IN J
            ==> abs(c * (fee / M - (a:V->J->real) v i)) <= c * K1`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ABS_MUL;
        REAL_ARITH `&0 < c ==> abs c = c`] THEN
      ASM_SMT_TAC[REAL_LE_LMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:J->real) IN Om /\ (\i:J. y i + c * (fee / M)) IN Om /\
      (!v. v IN V ==> (\i:J. ((y:J->real) i + c * (fee / M)) -
                            c * (a:V->J->real) v i) IN Om)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(C:(J->real)->real->real) (\i:J. y i + c * (fee / M)) (c * (fee / M)) =
      (B:(J->real)->real) y`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`\i:J. (y:J->real) i + c * (fee / M)`;
      `c:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!v. (\i:J. ((y:J->real) i + c * (fee / M)) - c * (a:V->J->real) v i) =
          (\i. y i + c * (fee / M - a v i))`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `sum V (\v. (w:V->real) v / M *
                 (B:(J->real)->real) (\i. (y:J->real) i +
                                          c * (fee / M - (a:V->J->real) v i))) +
      c * U / M =
      (sum V (\v. w v * B (\i. y i + c * (fee / M - a v i))) + c * U) / M`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; GSYM SUM_RMUL] THEN
      BINOP_TAC THENL
       [ASM_SMT_TAC[SUM_EQ];
        REAL_ARITH_TAC];
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  ABBREV_TAC `dd = hz * (surplus / M)` THEN
  SUBGOAL_THEN `&0 <= dd` ASSUME_TAC THENL
   [EXPAND_TAC "dd" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= dd / peak /\ dd / peak <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\i:J. &0) IN Om /\ (\i:J. --dd) IN Om` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(C:(J->real)->real->real) (\i. &0) (&0) = (B:(J->real)->real) (\i:J. &0) /\
    C (\i. &0) dd = B (\i:J. --dd)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(C:(J->real)->real->real) (\i. &0) dd <=
    (&1 - dd / peak) * C (\i. &0) (&0) + dd / peak * C (\i. &0) peak`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[real_convex_on; REAL_DIV_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(C:(J->real)->real->real) (\i. &0) peak <= base /\
                b <= (B:(J->real)->real) (\i:J. &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `dd / peak * (b - base) <=
    dd / peak * ((B:(J->real)->real) (\i:J. &0) -
                 (C:(J->real)->real->real) (\i. &0) peak)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `(C:(J->real)->real->real) (\i. &0) (&0) = (B:(J->real)->real) (\i:J. &0)`;
    ASSUME `(C:(J->real)->real->real) (\i. &0) dd = B (\i:J. --dd)`]) THEN
  SUBGOAL_THEN `dd / peak * (b - base) <= hz * (U / M)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `dd / peak * (b - base) = hz / (M * peak) * (surplus * (b - base)) /\
    hz * (U / M) = hz / (M * peak) * (peak * U)`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "dd" THEN CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC [`&0 < M`; `&0 < peak`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_LT_DIV; REAL_LT_MUL]);;
