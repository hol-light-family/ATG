(* ========================================================================= *)
(* Realizing a clock job for K = Q (Integral realization and estimates in    *)
(* the ERH paper). Only the correction output is built, as an integral       *)
(* signal r: split the anchor into its cells, run the formula on that vector *)
(* with one split per letter occurrence (a block reads one component,        *)
(* multiplies by the letter, splits and keeps one component), and sum over   *)
(* the end cells. Widths are controlled by the charge of the formula and     *)
(* the birth errors are budgeted with rh_birth_can (composition adds errors; *)
(* the total allowance depends on the number of leaves only).                *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_clock_integer_run.ml,                              *)
(* RH/rh_clock_integer_estimates.ml, RH/rh_reflection_fan_splitting.ml,      *)
(* RH/rh_resonance_birth_can.ml).                                            *)
(*  - RH_CLOCK_REALIZATION is stated for the ring of integers (the width     *)
(*    bound is rh_width_le on integers).                                     *)
(*  - States are views S with rh_birth_state S, the labels of a state are    *)
(*    the carrier of its view; rh_birth_can S e P (:H) (:L) has the phantom  *)
(*    cold price types, those at which the splitting theorem                 *)
(*    RH_FAN_SPLITTING (RH/rh_reflection_fan_theorem.ml, which this file     *)
(*    also needs) is cited.                                                  *)
(*  - Signals of integers on the labels, as in RH/rh_clock_peel_job.ml:      *)
(*    rh_clock_is_split, rh_clock_run and rh_clock_trace are taken over      *)
(*    product_ring (rh_view_carrier Tv) (\v. integer_ring), whose elements   *)
(*    are the signals RESTRICTION'ed to the carrier: the compositions of x,  *)
(*    of the letters and of yy with f, and the components of a vector xs,    *)
(*    are restricted to the carrier. Vectors of signals are xs:idx->C->int.  *)
(*  - A fan is the data n x y cut with rh_fan n x y cut; the number of its   *)
(*    bins is CARD (rh_fan_bins n); the end cells are a set with             *)
(*    ends SUBSET rh_fan_bins n; the walls are a function wall with          *)
(*    rh_cell (wall cc) on the bins; the correction formula is e with        *)
(*    rh_clock_is_correction p (rh_fan_bins n) t e rty for any phantom rty   *)
(*    (only its syntactic budget is used).                                   *)
(*  - The letters and the anchor are letters:rh_clock_letter->idx->int       *)
(*    (letters of the alphabet) and yy.                                      *)
(*  - RH_CLOCK_REALIZATION assumes rh_clock_params p.                        *)
(*  - What does not depend on the ring of integers is stated once, also for  *)
(*    RH/erh_clock_integer_realization.ml: ERH_CLOCK_REALIZATION_PROD (the   *)
(*    label product ring of any ring r on RESTRICTION'ed signals) with its   *)
(*    rewrites ERH_CLOCK_REALIZATION_PROD_TAC, and                           *)
(*    RH_CLOCK_REALIZATION_CAN_RUN_OF_WIDTH (the induction on the formula    *)
(*    for a ring r and a width predicate wd that is compatible with the      *)
(*    ring operations) and RH_CLOCK_REALIZATION_OF_WIDTH (the realization    *)
(*    for r and wd from walls that split the signals of the fan).            *)
(*                                                                           *)
(* Priority: prioritize_real (widths, budgets); integers are typed.          *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_clock_formula_api.ml";;
needs "RH/rh_clock_integer_run.ml";;
needs "RH/rh_reflection_fan_splitting.ml";;
needs "RH/rh_clock_integer_estimates.ml";;
needs "RH/rh_primes_digit_width.ml";;
needs "RH/rh_resonance_birth_can.ml";;
needs "RH/rh_reflection_fan_theorem.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: label product rings over a carrier, the zero cell, and  *)
(* the induction on the formula.                                             *)
(* ------------------------------------------------------------------------- *)

(* The label product ring of any ring r on RESTRICTION'ed signals, and its   *)
(* rewrites as a tactic.                                                     *)

let ERH_CLOCK_REALIZATION_PROD = prove
 (`!(r:A ring) (E:idx->bool).
        (!a. RESTRICTION E a IN ring_carrier (product_ring E (\v. r)) <=>
             !i. i IN E ==> a i IN ring_carrier r) /\
        (!a b. ring_mul (product_ring E (\v. r))
                 (RESTRICTION E a) (RESTRICTION E b) =
               RESTRICTION E (\i. ring_mul r (a i) (b i))) /\
        (!a b. ring_add (product_ring E (\v. r))
                 (RESTRICTION E a) (RESTRICTION E b) =
               RESTRICTION E (\i. ring_add r (a i) (b i))) /\
        ring_0 (product_ring E (\v. r)) = RESTRICTION E (\i. ring_0 r) /\
        (!n. ring_of_int (product_ring E (\v. r)) n =
             RESTRICTION E (\i. ring_of_int r n)) /\
        (!(s:B->bool) a.
            FINITE s /\ (!j i. j IN s /\ i IN E ==> a j i IN ring_carrier r)
            ==> ring_sum (product_ring E (\v. r)) s
                  (\j. RESTRICTION E (a j)) =
                RESTRICTION E (\i. ring_sum r s (\j. a j i)))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!m. ring_of_num (product_ring E (\v:idx. (r:A ring))) m =
        RESTRICTION E (\i. ring_of_num r m)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_SIMP_TAC[ring_of_num; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION; RESTRICTION;
    FORALL_INT_CASES; RING_OF_INT_CASES; RING_SUM_PRODUCT_RING]);;

let ERH_CLOCK_REALIZATION_PROD_TAC =
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 (SPEC_ALL ERH_CLOCK_REALIZATION_PROD));
              CONJUNCT1(CONJUNCT2(CONJUNCT2 (SPEC_ALL ERH_CLOCK_REALIZATION_PROD)));
              CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 (SPEC_ALL ERH_CLOCK_REALIZATION_PROD))));
              CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
                (SPEC_ALL ERH_CLOCK_REALIZATION_PROD)))))];;

let RH_CLOCK_REALIZATION_SUP_ZERO = prove
 (`!W. rh_cell W ==> rh_cell_sup rh_cell_zero W = W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_cell_sup; rh_cell_zero] THEN
  ASM_SMT_TAC[RH_CELL_ZERO_MEM; CONVEX_HULL_EQ; RH_CELL_CONVEX]);;

let RH_CLOCK_REALIZATION_HOLDS_ZERO = prove
 (`!(V:(real^2)view) (x:idx->A). rh_view_holds_on (rh_view_center V) rh_cell_zero x`,
  ASM_SIMP_TAC[rh_view_holds_on; rh_cell_zero; IN_SING; RH_VIEW_HOLDS_ZERO]);;

(* The induction on the formula, over a ring r and a width predicate wd      *)
(* that is compatible with the ring operations (the integers with            *)
(* rh_width_le; the integers of a number field with erh_width_le): the       *)
(* first hypothesis is the core operation for wd.                            *)

let RH_CLOCK_REALIZATION_CAN_RUN_OF_WIDTH = prove
 (`!(r:A ring) (wd:A->real->bool) p (c:C->bool) hold eta_r (hty:H->bool)
    (lty:L->bool).
        (!S x h.
           rh_birth_state S /\ &0 <= h /\ h <= rh_clock_realization_q p /\
           (!i. i IN rh_view_carrier S ==> wd (x i) h)
           ==> rh_birth_can S (&1 / rh_clock_realization_q p)
                 (\Tv f (xs:idx->C->A).
                    (!i cc. i IN rh_view_carrier Tv /\ cc IN c
                            ==> wd (xs i cc)
                                  (h + rh_clock_realization_overhead p)) /\
                    rh_clock_is_split
                      (product_ring (rh_view_carrier Tv) (\v. r)) c
                      (hold Tv)
                      (RESTRICTION (rh_view_carrier Tv) (\e. x (f e)))
                      (\cc. RESTRICTION (rh_view_carrier Tv) (\e. xs e cc)))
                 hty lty) /\
        ((!x y h h'. wd x h /\ wd y h' ==> wd (ring_mul r x y) (h + h')) /\
         (!n h. abs(real_of_int n) <= exp h ==> wd (ring_of_int r n) h) /\
         (!h. wd (ring_0 r) h) /\
         (!x y h h' u. wd x h /\ wd y h' /\ exp h + exp h' <= exp u
                       ==> wd (ring_add r x y) u)) /\
        rh_clock_params p /\ FINITE c /\ &0 <= eta_r
        ==> !e. rh_clock_formula_over c (rh_clock_letters (rh_clock_params_big_b p)) e
                ==> !h S letters x.
                      &0 <= h /\
                      h + rh_clock_realization_charge p eta_r e <=
                      rh_clock_realization_q p /\
                      rh_birth_state S /\
                      (!l i. l IN rh_clock_letters (rh_clock_params_big_b p) /\
                             i IN rh_view_carrier S
                             ==> wd (letters l i)
                                   (&(rh_clock_params_big_b p) pow 3 +
                                    &(rh_clock_letter_cost l) * eta_r)) /\
                      (!i cc. i IN rh_view_carrier S /\ cc IN c
                              ==> wd (x i cc) h)
                      ==> rh_birth_can S
                            (&(rh_clock_expr_leaves e) *
                             (&1 / rh_clock_realization_q p))
                            (\Tv f (y:idx->C->A).
                               (!i cc. i IN rh_view_carrier Tv /\ cc IN c
                                       ==> wd (y i cc)
                                             (h + rh_clock_realization_charge p eta_r e)) /\
                               rh_clock_run
                                 (product_ring (rh_view_carrier Tv) (\v. r)) c
                                 (hold Tv)
                                 (\l. RESTRICTION (rh_view_carrier Tv)
                                        (\e'. letters l (f e')))
                                 e
                                 (\cc. RESTRICTION (rh_view_carrier Tv) (\e'. x (f e') cc))
                                 (\cc. RESTRICTION (rh_view_carrier Tv) (\e'. y e' cc)))
                            hty lty`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
   let split = CONJUNCT1 th and ws = CONJUNCTS(CONJUNCT1(CONJUNCT2 th)) in
   let wmul = el 0 ws and wint = el 1 ws and wzero = el 2 ws and wadd = el 3 ws in
   (STRIP_ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)) THEN
    MATCH_MP_TAC rh_clock_expr_INDUCT THEN
    REWRITE_TAC[rh_clock_formula_over; rh_clock_expr_leaves] THEN
    REPEAT CONJ_TAC) THENL
  [(MAP_EVERY X_GEN_TAC [`z:int`; `keep:C->bool`; `h:real`; `S:(real^2)view`;
                      `letters:rh_clock_letter->idx->A`; `x:idx->C->A`] THEN
  STRIP_TAC THEN MATCH_MP_TAC RH_BIRTH_CAN_PURE THEN
  EXISTS_TAC `\(i:idx) (cc:C). ring_mul (r:A ring)
                (ring_of_int r (if keep cc then z else &0)) ((x:idx->C->A) i cc)` THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN
    MATCH_MP_TAC wmul THEN CONJ_TAC THENL
     [MATCH_MP_TAC wint THEN REWRITE_TAC[RH_CLOCK_REALIZATION_CHARGE_DIAG];
      ASM_MESON_TAC[rh_birth_hom]];
    MATCH_MP_TAC RH_CLOCK_RUN_DIAG_RULE THEN X_GEN_TAC `cc:C` THEN DISCH_TAC THEN
    ERH_CLOCK_REALIZATION_PROD_TAC]);
   (MAP_EVERY X_GEN_TAC [`dst:C`; `src:C`; `l:rh_clock_letter`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_CLOCK_REALIZATION_CHARGE_BLOCK] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_CLOCK_REALIZATION_OVERHEAD_NONNEG) THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`S:(real^2)view`;
    `\i:idx. ring_mul (r:A ring) ((letters:rh_clock_letter->idx->A) l i)
                                 ((x:idx->C->A) i (src:C))`;
    `h + &(rh_clock_params_big_b p) pow 3 + &(rh_clock_letter_cost l) * eta_r`]
   split) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[wmul; REAL_POW_LE; REAL_LE_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LID] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MAP)) THEN
  EXISTS_TAC `\(t:idx) (v:C->A) (cc:C). if cc = dst then v dst else ring_0 (r:A ring)` THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`; `xs:idx->C->A`] THEN
  REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[wzero];
    MATCH_MP_TAC RH_CLOCK_RUN_BLOCK_RULE THEN
    EXISTS_TAC `\cc:C. RESTRICTION (rh_view_carrier (Tv:(real^2)view))
                         (\e. (xs:idx->C->A) e cc)` THEN
    ASM_REWRITE_TAC[] THEN ERH_CLOCK_REALIZATION_PROD_TAC THEN
    ASM_SMT_TAC[]]);
   (MAP_EVERY X_GEN_TAC [`f1:(C,rh_clock_letter)rh_clock_expr`;
                      `f2:(C,rh_clock_letter)rh_clock_expr`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih1") (LABEL_TAC "ih2")) THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `h + rh_clock_realization_charge p eta_r (f1:(C,rh_clock_letter)rh_clock_expr) <=
    h + rh_clock_realization_charge p eta_r (rh_clock_expr_add f1 f2) /\
    h + rh_clock_realization_charge p eta_r (f2:(C,rh_clock_letter)rh_clock_expr) <=
    h + rh_clock_realization_charge p eta_r (rh_clock_expr_add f1 f2)`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN
    ASM_SMT_TAC[REAL_EXP_POS_LT; RH_CLOCK_REALIZATION_CHARGE_ADD];
    ALL_TAC] THEN
  REMOVE_THEN "ih1" MP_TAC THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`h:real`; `S:(real^2)view`;
                             `letters:rh_clock_letter->idx->A`; `x:idx->C->A`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  REMOVE_THEN "ih2" MP_TAC THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`h:real`; `S:(real^2)view`;
                             `letters:rh_clock_letter->idx->A`; `x:idx->C->A`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th2 -> FIRST_X_ASSUM(fun th1 ->
    MP_TAC(MATCH_MP RH_BIRTH_CAN_PROD (CONJ th1 th2)))) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MAP)) THEN
  EXISTS_TAC `\(t:idx) (z:(C->A)#(C->A)) (cc:C).
                 ring_add (r:A ring) (FST z cc) (SND z cc)` THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`; `z:idx->(C->A)#(C->A)`] THEN
  REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[wadd; RH_CLOCK_REALIZATION_CHARGE_ADD];
    MATCH_MP_TAC RH_CLOCK_RUN_ADD_RULE THEN
    MAP_EVERY EXISTS_TAC
     [`\cc:C. RESTRICTION (rh_view_carrier (Tv:(real^2)view))
                (\e'. FST ((z:idx->(C->A)#(C->A)) e') cc)`;
      `\cc:C. RESTRICTION (rh_view_carrier (Tv:(real^2)view))
                (\e'. SND ((z:idx->(C->A)#(C->A)) e') cc)`] THEN
    ASM_SIMP_TAC[] THEN ERH_CLOCK_REALIZATION_PROD_TAC]);
   (MAP_EVERY X_GEN_TAC [`f1:(C,rh_clock_letter)rh_clock_expr`;
                      `f2:(C,rh_clock_letter)rh_clock_expr`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih1") (LABEL_TAC "ih2")) THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RH_CLOCK_REALIZATION_CHARGE_MUL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `eta_r:real`; `f1:(C,rh_clock_letter)rh_clock_expr`]
    RH_CLOCK_REALIZATION_CHARGE_NONNEG) THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `eta_r:real`; `f2:(C,rh_clock_letter)rh_clock_expr`]
    RH_CLOCK_REALIZATION_CHARGE_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REMOVE_THEN "ih2" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`h:real`; `S:(real^2)view`;
                             `letters:rh_clock_letter->idx->A`; `x:idx->C->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_BIND)) THEN
  EXISTS_TAC `&(rh_clock_expr_leaves (f1:(C,rh_clock_letter)rh_clock_expr)) *
              (&1 / rh_clock_realization_q p)` THEN
  CONJ_TAC THENL [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`; `y:idx->C->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "later"))) THEN
  USE_THEN "later" (MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RH_BIRTH_HOM_ID]; ALL_TAC] THEN
  REWRITE_TAC[I_O_ID] THEN STRIP_TAC THEN
  REMOVE_THEN "ih1" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`h + rh_clock_realization_charge p eta_r (f2:(C,rh_clock_letter)rh_clock_expr)`;
    `Tv:(real^2)view`;
    `\l i. (letters:rh_clock_letter->idx->A) l ((f:idx->idx) i)`;
    `y:idx->C->A`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_birth_hom];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_WEAKEN)) THEN
  MAP_EVERY X_GEN_TAC [`U:(real^2)view`; `g:idx->idx`; `z:idx->C->A`] THEN
  REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "later" (MP_TAC o SPECL [`U:(real^2)view`; `g:idx->idx`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MATCH_MP_TAC RH_CLOCK_RUN_MUL_RULE THEN
    ASM_SMT_TAC[]])]));;

(* ------------------------------------------------------------------------- *)
(* Realizing a correction formula on the integral letters.                   *)
(* ------------------------------------------------------------------------- *)

(* The realization over a ring r and a width predicate wd that is compatible *)
(* with the ring operations and with finite sums, for walls that split the   *)
(* signals of the fan (the first hypothesis: what the splitting theorem of   *)
(* the fan gives at Q = rh_clock_realization_q p): split the anchor, run     *)
(* the formula, sum over the end cells.                                      *)

let RH_CLOCK_REALIZATION_OF_WIDTH = prove
 (`!(r:A ring) (wd:A->real->bool) (hty:H->bool) (lty:L->bool) (rty:R->bool)
    p n t e ends eta_r S letters yy wall.
        (!S U (x:idx->A) h.
            rh_birth_state S /\ rh_cell U /\ &0 <= h /\
            h <= rh_clock_realization_q p /\
            (!e. e IN rh_view_carrier S ==> wd (x e) h) /\
            rh_view_holds_on (rh_view_center S) U x
            ==> rh_birth_can S (&1 / rh_clock_realization_q p)
                  (\Tv g (y:idx->rh_fan_bin->A).
                      (!e. e IN rh_view_carrier Tv
                           ==> ring_sum r (rh_fan_bins n) (y e) = x (g e)) /\
                      (!i. i IN rh_fan_bins n
                           ==> rh_view_holds_on (rh_view_center Tv)
                                 (rh_cell_sup U (wall i)) (\e. y e i)) /\
                      (!e i. e IN rh_view_carrier Tv /\ i IN rh_fan_bins n
                             ==> wd (y e i)
                                   (h + &10000 *
                                    lib_rlog (rh_clock_realization_q p) pow 2)))
                  hty lty) /\
        ((!x y h h'. wd x h /\ wd y h' ==> wd (ring_mul r x y) (h + h')) /\
         (!n h. abs(real_of_int n) <= exp h ==> wd (ring_of_int r n) h) /\
         (!h. wd (ring_0 r) h) /\
         (!x y h h' u. wd x h /\ wd y h' /\ exp h + exp h' <= exp u
                       ==> wd (ring_add r x y) u)) /\
        ((!x h. wd x h ==> x IN ring_carrier r) /\
         (!x h h'. wd x h /\ h <= h' ==> wd x h') /\
         (!(f:rh_fan_bin->A) s h h'.
              FINITE s /\ (!i. i IN s ==> wd (f i) h) /\ &(CARD s) <= exp h'
              ==> wd (ring_sum r s f) (h + h'))) /\
        (!i. i IN rh_fan_bins n ==> rh_cell (wall i)) /\
        rh_clock_params p /\
        &(CARD (rh_fan_bins n)) <= exp(&(rh_clock_params_big_b p) pow 4) /\
        rh_clock_is_correction p (rh_fan_bins n) t e rty /\
        ends SUBSET rh_fan_bins n /\
        &0 <= eta_r /\ eta_r <= &(rh_clock_params_big_b p) pow 402 /\
        rh_birth_state S /\
        (!l i. l IN rh_clock_letters (rh_clock_params_big_b p) /\
               i IN rh_view_carrier S
               ==> wd (letters l i)
                     (&(rh_clock_params_big_b p) pow 3 +
                      &(rh_clock_letter_cost l) * eta_r)) /\
        (!i. i IN rh_view_carrier S ==> wd (yy i) (&(rh_clock_params_big_b p)))
        ==> rh_birth_can S (rh_clock_params_tol p)
              (\Tv f (z:idx->A).
                 (!i. i IN rh_view_carrier Tv
                      ==> wd (z i)
                            ((&(rh_clock_params_d p) -
                              &(rh_clock_params_m p)) * eta_r +
                             &(rh_clock_params_m p) *
                             &(rh_clock_params_big_b p) pow 200)) /\
                 rh_clock_trace
                   (product_ring (rh_view_carrier Tv) (\v. r))
                   (rh_fan_bins n)
                   (\cc z. rh_view_holds_on (rh_view_center Tv)
                             (wall cc) z)
                   (\l. RESTRICTION (rh_view_carrier Tv)
                          (\e'. letters l (f e')))
                   (RESTRICTION (rh_view_carrier Tv) (\e'. yy (f e')))
                   e ends (RESTRICTION (rh_view_carrier Tv) z))
              hty lty`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
   let sup = CONJUNCT1 th and wth = CONJUNCT1(CONJUNCT2 th)
   and ws = CONJUNCTS(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) in
   let wcar = el 0 ws and wmono = el 1 ws and wsum = el 2 ws in
   let run = BETA_RULE(ISPECL
    [`r:A ring`; `wd:A->real->bool`; `p:rh_clock_params`; `rh_fan_bins n`;
     `\(Tv:(real^2)view) cc (z:idx->A).
         rh_view_holds_on (rh_view_center Tv)
           ((wall:rh_fan_bin->real^2->bool) cc) z`;
     `eta_r:real`; `hty:H->bool`; `lty:L->bool`]
    RH_CLOCK_REALIZATION_CAN_RUN_OF_WIDTH) in
   STRIP_ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))) THEN
   MAP_EVERY (MP_TAC o SPEC_ALL)
    [RH_CLOCK_REALIZATION_BASE_LE_Q; RH_CLOCK_REALIZATION_OVERHEAD_NONNEG] THEN
   ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
   SUBGOAL_THEN
    `lib_rlog (rh_clock_realization_q p) = log (rh_clock_realization_q p)`
   ASSUME_TAC THENL
    [ASM_SIMP_TAC[LIB_RLOG_POS; rh_clock_realization_q; REAL_EXP_POS_LT];
     ALL_TAC] THEN
   SUBGOAL_THEN (lhand(lhand(concl run))) (LABEL_TAC "split") THENL
    [MAP_EVERY X_GEN_TAC [`T0:(real^2)view`; `x0:idx->A`; `h0:real`] THEN
     STRIP_TAC THEN
     MP_TAC(SPECL [`T0:(real^2)view`; `rh_cell_zero`; `x0:idx->A`; `h0:real`]
       sup) THEN
     ASM_REWRITE_TAC[RH_CELL_ZERO; RH_CLOCK_REALIZATION_HOLDS_ZERO] THEN
     DISCH_THEN(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_WEAKEN)) THEN
     MAP_EVERY X_GEN_TAC
      [`U:(real^2)view`; `g:idx->idx`; `xs:idx->rh_fan_bin->A`] THEN
     REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
     CONJ_TAC THENL
      [ASM_SIMP_TAC[rh_clock_realization_overhead]; ALL_TAC] THEN
     SUBGOAL_THEN
      `!u cc. u IN rh_view_carrier (U:(real^2)view) /\ cc IN rh_fan_bins n
              ==> (xs:idx->rh_fan_bin->A) u cc IN ring_carrier r`
     ASSUME_TAC THENL [ASM_MESON_TAC[wcar]; ALL_TAC] THEN
     REWRITE_TAC[rh_clock_is_split] THEN REPEAT CONJ_TAC THENL
      [ASM_SIMP_TAC[ERH_CLOCK_REALIZATION_PROD];
       ASM_SIMP_TAC[ERH_CLOCK_REALIZATION_PROD; RH_FAN_BIN_CARD; RESTRICTION_EXTENSION; ETA_AX];
       ASM_SMT_TAC[RH_VIEW_HOLDS_ON_CONGR; RH_CLOCK_REALIZATION_SUP_ZERO; RH_VIEW_REL_CENTER;
         RESTRICTION]];
     ALL_TAC] THEN
   REMOVE_THEN "split" (fun split ->
   FIRST_ASSUM(STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [rh_clock_is_correction]) THEN
   MP_TAC(ISPECL [`p:rh_clock_params`; `rh_fan_bins n`; `t:rh_fan_bin->real`;
                  `eta_r:real`; `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`]
     (INST_TYPE [`:R`,`:R`] RH_CLOCK_REALIZATION_WIDTH_WITH_CHARGE)) THEN
   MP_TAC(SPEC_ALL RH_CLOCK_REALIZATION_WIDTH_LE_Q) THEN
   ASM_SIMP_TAC[rh_clock_is_correction] THEN REPEAT DISCH_TAC THEN
   MP_TAC(SPECL [`S:(real^2)view`; `yy:idx->A`; `&(rh_clock_params_big_b p)`]
     split) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
   DISCH_THEN(MATCH_MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_BIND)) THEN
   EXISTS_TAC
    `&(rh_clock_expr_leaves (e:(rh_fan_bin,rh_clock_letter)rh_clock_expr)) *
     (&1 / rh_clock_realization_q p)` THEN
   CONJ_TAC THENL
    [MATCH_MP_TAC RH_CLOCK_REALIZATION_BIRTH THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   MAP_EVERY X_GEN_TAC
    [`Tv:(real^2)view`; `f:idx->idx`; `xs:idx->rh_fan_bin->A`] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "later"))) THEN
   USE_THEN "later" (MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[RH_BIRTH_HOM_ID]; ALL_TAC] THEN
   REWRITE_TAC[I_O_ID] THEN STRIP_TAC THEN
   MP_TAC run THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[split; wth; RH_FAN_BIN_CARD]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o SPEC
    `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o SPECL
    [`&(rh_clock_params_big_b p) + rh_clock_realization_overhead p`;
     `Tv:(real^2)view`;
     `\l i. (letters:rh_clock_letter->idx->A) l ((f:idx->idx) i)`;
     `xs:idx->rh_fan_bin->A`]) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[REAL_POW_LE; rh_birth_hom]; ALL_TAC] THEN
   DISCH_THEN(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_MAP)) THEN
   EXISTS_TAC `\(t:idx) (z:rh_fan_bin->A).
                 ring_sum (r:A ring) (ends:rh_fan_bin->bool) z` THEN
   MAP_EVERY X_GEN_TAC
    [`U:(real^2)view`; `g:idx->idx`; `z:idx->rh_fan_bin->A`] THEN
   REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
   REMOVE_THEN "later" (MP_TAC o SPECL [`U:(real^2)view`; `g:idx->idx`]) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   REWRITE_TAC[o_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
    [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN MATCH_MP_TAC wmono THEN
     EXISTS_TAC
      `(&(rh_clock_params_big_b p) + rh_clock_realization_overhead p +
        rh_clock_realization_charge p eta_r
          (e:(rh_fan_bin,rh_clock_letter)rh_clock_expr)) +
       &(rh_clock_params_big_b p) pow 4` THEN
     ASM_SMT_TAC[wsum; CARD_SUBSET; RH_FAN_BIN_CARD; FINITE_SUBSET];
     REWRITE_TAC[rh_clock_trace] THEN
     MAP_EVERY EXISTS_TAC
      [`\cc:rh_fan_bin. RESTRICTION (rh_view_carrier (U:(real^2)view))
                          (\e'. (xs:idx->rh_fan_bin->A) (g e') cc)`;
       `\cc:rh_fan_bin. RESTRICTION (rh_view_carrier (U:(real^2)view))
                          (\e'. (z:idx->rh_fan_bin->A) e' cc)`] THEN
     ASM_SIMP_TAC[] THEN
     W(MP_TAC o PART_MATCH (lhand o rand)
         (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
           (SPEC_ALL ERH_CLOCK_REALIZATION_PROD)))))) o rand o snd) THEN
     ANTS_TAC THENL
      [ASM_SMT_TAC[wcar; FINITE_SUBSET; RH_FAN_BIN_CARD];
       DISCH_THEN SUBST1_TAC] THEN
     REWRITE_TAC[ETA_AX]])));;

(* The trace takes RESTRICTION (rh_view_carrier Tv) r; r itself is           *)
(* unconstrained off the carrier.                                            *)
let RH_CLOCK_REALIZATION = prove
 (`!(hty:H->bool) (lty:L->bool) (rty:R->bool).
        ?B0. !p n x y cut t e ends eta_r S letters yy.
              rh_clock_params p /\ B0 <= rh_clock_params_big_b p /\
              rh_fan n x y cut /\
              &(CARD (rh_fan_bins n)) <= exp(&(rh_clock_params_big_b p) pow 4) /\
              rh_clock_is_correction p (rh_fan_bins n) t e rty /\
              ends SUBSET rh_fan_bins n /\
              &0 <= eta_r /\ eta_r <= &(rh_clock_params_big_b p) pow 402 /\
              rh_birth_state S /\
              (!l i. l IN rh_clock_letters (rh_clock_params_big_b p) /\
                     i IN rh_view_carrier S
                     ==> rh_width_le (letters l i)
                           (&(rh_clock_params_big_b p) pow 3 +
                            &(rh_clock_letter_cost l) * eta_r)) /\
              (!i. i IN rh_view_carrier S
                   ==> rh_width_le (yy i) (&(rh_clock_params_big_b p)))
              ==> ?wall.
                    (!cc. cc IN rh_fan_bins n ==> rh_cell (wall cc)) /\
                    (!cc P. cc IN rh_fan_bins n /\
                            ~(P IN rh_fan_inside n x y cut cc)
                            ==> rh_clock_params_z p * norm P <=
                                rh_pl_fun (rh_cell_support (wall cc)) P) /\
                    rh_birth_can S (rh_clock_params_tol p)
                      (\Tv f (r:idx->int).
                         (!i. i IN rh_view_carrier Tv
                              ==> rh_width_le (r i)
                                    ((&(rh_clock_params_d p) -
                                      &(rh_clock_params_m p)) * eta_r +
                                     &(rh_clock_params_m p) *
                                     &(rh_clock_params_big_b p) pow 200)) /\
                         rh_clock_trace
                           (product_ring (rh_view_carrier Tv)
                                         (\v. integer_ring))
                           (rh_fan_bins n)
                           (\cc z. rh_view_holds_on (rh_view_center Tv)
                                     (wall cc) z)
                           (\l. RESTRICTION (rh_view_carrier Tv)
                                  (\e'. letters l (f e')))
                           (RESTRICTION (rh_view_carrier Tv) (\e'. yy (f e')))
                           e ends (RESTRICTION (rh_view_carrier Tv) r))
                      hty lty`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`hty:H->bool`; `lty:L->bool`] RH_FAN_SPLITTING) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (LABEL_TAC "fan")) THEN
  MP_TAC(SPEC `C0:real` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `B0:num`) THEN
  EXISTS_TAC `B0:num` THEN
  MAP_EVERY X_GEN_TAC [`p:rh_clock_params`; `n:num`; `fx:real^2`; `fy:real^2`;
                       `cut:num->real`; `t:rh_fan_bin->real`;
                       `e:(rh_fan_bin,rh_clock_letter)rh_clock_expr`;
                       `ends:rh_fan_bin->bool`; `eta_r:real`; `S:(real^2)view`;
                       `letters:rh_clock_letter->idx->int`; `yy:idx->int`] THEN
  STRIP_TAC THEN
  MAP_EVERY (MP_TAC o SPEC_ALL)
   [RH_CLOCK_REALIZATION_BASE_LE_Q; RH_CLOCK_REALIZATION_CELLS_LE_Q;
    RH_CLOCK_REALIZATION_WALLS_LE_Q] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REMOVE_THEN "fan" (MP_TAC o SPEC `rh_clock_realization_q p`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[rh_fan_splitting] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `fx:real^2`; `fy:real^2`; `cut:num->real`] o
             CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RH_FAN_BIN_CARD]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `wall:rh_fan_bin->real^2->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `rh_clock_realization_q p * norm(P:real^2)` THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; NORM_POS_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_CLOCK_REALIZATION_OF_WIDTH; INTEGER_RING; INTEGER_RING_OF_INT; I_THM;
    INTEGER_RING_SUM; IN_UNIV; RH_WIDTH_LE_ZERO; RH_WIDTH_LE_MUL; RH_WIDTH_LE_INT_CAST;
    RH_WIDTH_LE_ADD_OF_LE; RH_WIDTH_LE_MONO; RH_WIDTH_LE_SUM_OF_CARD]);;
