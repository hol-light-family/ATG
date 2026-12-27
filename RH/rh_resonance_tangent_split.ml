(* ========================================================================= *)
(* Local representatives. A fixed symbolic split per genuine vector and      *)
(* degree: the local part rep obeys the graded bound when the vector is      *)
(* ready (depth at the common wall and at the curved profile on the band),   *)
(* tight on the zone by RH_RESONANCE_TANGENT_LOCATE                          *)
(* (RH_RESONANCE_TANGENT_READY_TIGHT); the remainder rem has high depth on   *)
(* the wider strip (_READY_REM_HIGH); both pieces preserve the bin wall      *)
(* bounds (finitely many bins; _READY_HIGH_OFF, _READY_REM_OFF), as used in  *)
(* the multiplication argument. That a vector models a genuine vector        *)
(* (agreement near the tangent) is additive                                  *)
(* (RH_RESONANCE_TANGENT_MODELS_SUB, _MODELS_SUM) and transfers to           *)
(* congruences of representatives (RH_RESONANCE_TANGENT_READY_CONG).         *)
(*                                                                           *)
(* Encoding (RH/rh_resonance_tangent_grades.ml,                              *)
(* RH/rh_resonance_tangent_locate.ml, RH/rh_reflection_probes_depth.ml,      *)
(* RH/rh_resonance_geometry_bins.ml, RH/rh_resonance_sig.ml).                *)
(*  - A depth model is the data (r, iota, has) with                          *)
(*    rh_probes_depth q Es r iota has (label set Es:E->bool, ring r:A ring,  *)
(*    iota:(E->int)->A); the vectors with n lanes form the ring              *)
(*    rh_resonance_tangent_vec r n; deep, high, tight and congruent are      *)
(*    rh_resonance_tangent_deep, _high, _tight, _cong of                     *)
(*    RH/rh_resonance_tangent_grades.ml.                                     *)
(*  - The genuine vectors (n lanes of signals) have the type num->E->int     *)
(*    and form the new ring rh_resonance_tangent_sig_ring q Es n =           *)
(*    product_ring of the lanes a < n and the signal ring                    *)
(*    rh_probes_signal_ring q Es; they are the elements of its carrier.      *)
(*  - The lift of a genuine vector is rh_resonance_tangent_lift iota n       *)
(*    (lanewise iota, RESTRICTION to the lanes); that it is a ring           *)
(*    homomorphism is RH_RESONANCE_TANGENT_LIFT_HOM.                         *)
(*  - Pulse parameters p:num#real with rh_resonance_params q p; a tangent is *)
(*    a triple l with rh_resonance_tangent q p (rh_resonance_params_psi q p) *)
(*    l; the scales W, T, eta, B, k are rh_resonance_params_w p, _t, _eta,   *)
(*    _b, _k, psi is rh_resonance_params_psi q p, the zone, the strip and    *)
(*    the penalty of l are rh_resonance_tangent_zone p l, _strip p l,        *)
(*    _penalty p l. The bins are rh_resonance_params_bin p and the sector of *)
(*    a bin b is rh_resonance_params_bin_sector p b. PL is rh_is_pl.         *)
(*  - That x is ready in degree i is                                         *)
(*    rh_resonance_tangent_ready q p iota has n i x (1 <= i <= k and a depth *)
(*    of the lift of x with the two lower bounds); the region off a bin b is *)
(*    rh_resonance_tangent_off p b; rep and rem are                          *)
(*    rh_resonance_tangent_rep q r iota has p l i n x (by the choice         *)
(*    operator, from RH_RESONANCE_TANGENT_SPLIT_EXISTS_REP) and              *)
(*    rh_resonance_tangent_rem q r iota has p l i n x (the lift of x minus   *)
(*    rep); that y models x is rh_resonance_tangent_models r iota has p l i  *)
(*    n x y (y is tight on the zone, and the lift of x minus y is high on    *)
(*    the zone).                                                             *)
(*  - The theorems assume the depth model, the validity of the parameters    *)
(*    and of the tangent, genuine vectors in the carrier of                  *)
(*    rh_resonance_tangent_sig_ring q Es n and vectors in the carrier of     *)
(*    rh_resonance_tangent_vec r n. RH_RESONANCE_TANGENT_REP_IN says that    *)
(*    rep and rem are vectors. RH_RESONANCE_TANGENT_SPLIT_SPLIT,             *)
(*    _SPLIT_COMBINE and _SPLIT_EXISTS_REP are internal.                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_grades.ml";;
needs "RH/rh_resonance_geometry_bins.ml";;
needs "RH/rh_resonance_sig.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Genuine vectors.                                                          *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_sig_ring = new_definition
 `rh_resonance_tangent_sig_ring (q:num) (Es:E->bool) (n:num) =
    product_ring {a:num | a < n} (\a. rh_probes_signal_ring q Es)`;;

let rh_resonance_tangent_lift = new_definition
 `rh_resonance_tangent_lift (iota:(E->int)->A) (n:num) (x:num->E->int) =
    RESTRICTION {a:num | a < n} (\a. iota (x a))`;;

let RH_RESONANCE_TANGENT_LIFT_HOM = prove
 (`!q (Es:E->bool) (r:A ring) iota has n.
        rh_probes_depth q Es r iota has
        ==> ring_homomorphism (rh_resonance_tangent_sig_ring q Es n,
                               rh_resonance_tangent_vec r n)
                              (rh_resonance_tangent_lift iota n)`,
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[rh_probes_depth; ring_homomorphism;
    rh_resonance_tangent_sig_ring; rh_resonance_tangent_vec; rh_resonance_tangent_lift;
    PRODUCT_RING; SUBSET; FORALL_IN_IMAGE; cartesian_product; IN_ELIM_THM; RESTRICTION; EXTENSIONAL;
    FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* Ready vectors, bin walls and the penalty.                                 *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_ready = new_definition
 `rh_resonance_tangent_ready (q:num) (p:num#real) (iota:(E->int)->A)
      (has:A->(real^2->real)->bool) (n:num) (i:num) (x:num->E->int) <=>
    1 <= i /\ i <= rh_resonance_params_k p /\
    ?f. rh_resonance_tangent_deep p has n (rh_resonance_tangent_lift iota n x) f /\
        (!P:real^2.
            rh_resonance_params_w p *
            max (&0) (--(rh_resonance_params_t p) * P$1 - P$2) <= f P) /\
        (!P:real^2.
            P$1 / &i IN real_interval[&1 + rh_resonance_params_eta p / &2,
                                      &q - rh_resonance_params_eta p / &2]
            ==> &i * rh_resonance_params_psi q p (P$1 / &i) <= f P)`;;

let rh_resonance_tangent_off = new_definition
 `rh_resonance_tangent_off (p:num#real) (b:rh_fan_bin) =
    {P:real^2 | ~(P IN rh_resonance_params_bin_sector p b) /\
                rh_resonance_params_b p pow 4 <=
                rh_resonance_params_w p * norm P}`;;

let RH_RESONANCE_TANGENT_PENALTY_IS_PL = prove
 (`!p (l:real#real#real) i. rh_is_pl (rh_resonance_tangent_penalty p l i)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `q = rh_pair_mk (inv(&i) % basis 1:real^2)
                            (--(rh_resonance_tangent_t0 l))` THEN
  SUBGOAL_THEN `rh_is_pl (\P. rh_resonance_params_b p pow 20 *
                    (max (rh_pair_eval q P) (--(rh_pair_eval q P)) -
                     inv(rh_resonance_params_b p pow 3)))` MP_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPEC
      `\P:real^2. max (rh_pair_eval q P) (--(rh_pair_eval q P)) -
                  inv(rh_resonance_params_b p pow 3)` RH_IS_PL_SMUL)) THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
      [`\P:real^2. max (rh_pair_eval q P) (--(rh_pair_eval q P))`;
       `\P:real^2. inv(rh_resonance_params_b p pow 3)`] RH_IS_PL_SUB)) THEN
    REWRITE_TAC[RH_IS_PL_CONST] THEN
    ASM_SMT_TAC[RH_IS_PL_MAX; RH_IS_PL_PAIR; RH_IS_PL_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] RH_IS_PL_CONGR) THEN
  X_GEN_TAC `P:real^2` THEN EXPAND_TAC "q" THEN
  SIMP_TAC[rh_resonance_tangent_penalty; rh_resonance_tangent_dev; RH_PAIR_MK_APPLY; DOT_LMUL;
    DOT_BASIS; DIMINDEX_2; ARITH] THEN
  AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Local representatives and remainders.                                     *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_rep = new_definition
 `rh_resonance_tangent_rep (q:num) (r:A ring) (iota:(E->int)->A)
      (has:A->(real^2->real)->bool) (p:num#real) (l:real#real#real)
      (i:num) (n:num) (x:num->E->int) =
    @y. y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        (rh_resonance_tangent_ready q p iota has n i x
         ==> rh_resonance_tangent_tight p l has i n y
               (rh_resonance_tangent_zone p l i) /\
             rh_resonance_tangent_high p has n
               (ring_sub (rh_resonance_tangent_vec r n)
                         (rh_resonance_tangent_lift iota n x) y)
               (rh_resonance_tangent_strip p l i) /\
             (!b. b IN rh_resonance_params_bin p /\
                  rh_resonance_tangent_high p has n
                    (rh_resonance_tangent_lift iota n x)
                    (rh_resonance_tangent_off p b)
                  ==> rh_resonance_tangent_high p has n y
                        (rh_resonance_tangent_off p b)))`;;

let rh_resonance_tangent_rem = new_definition
 `rh_resonance_tangent_rem (q:num) (r:A ring) (iota:(E->int)->A)
      (has:A->(real^2->real)->bool) (p:num#real) (l:real#real#real)
      (i:num) (n:num) (x:num->E->int) =
    ring_sub (rh_resonance_tangent_vec r n)
             (rh_resonance_tangent_lift iota n x)
             (rh_resonance_tangent_rep q r iota has p l i n x)`;;

let RH_RESONANCE_TANGENT_SPLIT_HIGH_EMPTY = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_vec r n)
        ==> rh_resonance_tangent_high p has n x {}`,
  ASM_SIMP_TAC[rh_resonance_tangent_high; rh_resonance_tangent_cap; NOT_IN_EMPTY;
    RH_RESONANCE_TANGENT_DEEP_BOT]);;

let RH_RESONANCE_TANGENT_SPLIT_COMBINE = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n)
        ==> ?S. rh_resonance_tangent_high p has n x S /\
                !b. b IN rh_resonance_params_bin p /\
                    rh_resonance_tangent_high p has n x
                      (rh_resonance_tangent_off p b)
                    ==> rh_resonance_tangent_off p b SUBSET S`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `UNIONS (IMAGE (rh_resonance_tangent_off p)
                 {b | b IN rh_resonance_params_bin p /\
                      rh_resonance_tangent_high p (has:A->(real^2->real)->bool)
                        n (x:num->A) (rh_resonance_tangent_off p b)})` THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET {b | b IN rh_resonance_params_bin p /\
                          rh_resonance_tangent_high p
                            (has:A->(real^2->real)->bool) n (x:num->A)
                            (rh_resonance_tangent_off p b)}
            ==> rh_resonance_tangent_high p has n (x:num->A)
                  (UNIONS (IMAGE (rh_resonance_tangent_off p) t))`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SMT_TAC[IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; RH_RESONANCE_TANGENT_SPLIT_HIGH_EMPTY;
      INSERT_SUBSET; RH_RESONANCE_TANGENT_HIGH_UNION];
    ASM_SMT_TAC[FINITE_SUBSET; rh_resonance_params_bin; RH_FAN_BIN_CARD]]);;

let RH_RESONANCE_TANGENT_SPLIT_DEPTH_SPLIT = prove
 (`!q (Es:E->bool) (r:A ring) iota has.
        rh_probes_depth q Es r iota has
        ==> !x f (g:pl) (h:pl).
              x IN ring_carrier (rh_probes_signal_ring q Es) /\ has (iota x) f /\
              (!P. min (rh_pl_fun g P) (rh_pl_fun h P) <= &0)
              ==> ?y. y IN ring_carrier r /\
                      has y (\P. f P + rh_pl_fun g P) /\
                      has (ring_sub r (iota x) y) (\P. f P + rh_pl_fun h P)`,
  ASM_SMT_TAC[rh_probes_depth]);;

let RH_RESONANCE_TANGENT_SPLIT_SPLIT = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x Fp.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_deep p has n (rh_resonance_tangent_lift iota n x) Fp
        ==> ?y. y IN ring_carrier (rh_resonance_tangent_vec r n) /\
                rh_resonance_tangent_deep p has n y
                  (\P. Fp P + max (&0) (rh_resonance_tangent_penalty p l i P)) /\
                rh_resonance_tangent_deep p has n
                  (ring_sub (rh_resonance_tangent_vec r n)
                            (rh_resonance_tangent_lift iota n x) y)
                  (\P. Fp P + max (&0) (--(rh_resonance_tangent_penalty p l i P)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = rh_resonance_params_c p` THEN
  ABBREV_TAC `pen = rh_pl_mk (rh_resonance_tangent_penalty p l i)` THEN
  SUBGOAL_THEN `!P. rh_pl_fun pen P = rh_resonance_tangent_penalty p l i P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PL_MK_APPLY; RH_RESONANCE_TANGENT_PENALTY_IS_PL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a < n
        ==> ?ya:A. ya IN ring_carrier (r:A ring) /\
                 (has:A->(real^2->real)->bool) ya
                   (\P. c * (Fp:real^2->real) P +
                             rh_pl_fun (rh_pl_smul c (rh_pl_sup rh_pl_zero pen)) P) /\
                 has (ring_sub r ((iota:(E->int)->A) ((x:num->E->int) a)) ya)
                     (\P. c * Fp P +
                          rh_pl_fun (rh_pl_smul c
                            (rh_pl_sup rh_pl_zero (rh_pl_neg pen))) P)`
  MP_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_SPLIT_DEPTH_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(x:num->E->int) IN
                   ring_carrier (rh_resonance_tangent_sig_ring q Es n)` THEN
      ASM_SIMP_TAC[rh_resonance_tangent_sig_ring; PRODUCT_RING; cartesian_product; IN_ELIM_THM];
      UNDISCH_TAC `rh_resonance_tangent_deep p (has:A->(real^2->real)->bool) n
                     (rh_resonance_tangent_lift (iota:(E->int)->A) n x) Fp` THEN
      ASM_SIMP_TAC[rh_resonance_tangent_deep; rh_resonance_tangent_lift; RESTRICTION; IN_ELIM_THM];
      ASM_SMT_TAC[RH_PL_SMUL_APPLY; RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY; RH_PL_NEG_APPLY;
        REAL_ENTIRE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y:num->A` (LABEL_TAC "Y") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `RESTRICTION {a:num | a < n} (Y:num->A)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[rh_resonance_tangent_vec; PRODUCT_RING; cartesian_product; IN_ELIM_THM;
      REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    REWRITE_TAC[rh_resonance_tangent_deep] THEN X_GEN_TAC `a:num` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    REMOVE_THEN "Y" (MP_TAC o SPEC `a:num`) THEN
    ASM_SIMP_TAC[RH_PL_SMUL_APPLY; RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY;
                    RH_PL_NEG_APPLY] THEN
    ASM_SMT_TAC[FUN_EQ_THM];
    REWRITE_TAC[rh_resonance_tangent_deep] THEN X_GEN_TAC `a:num` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RH_RESONANCE_TANGENT_VEC_LANE; RESTRICTION; IN_ELIM_THM;
      rh_resonance_tangent_lift] THEN
    REMOVE_THEN "Y" (MP_TAC o SPEC `a:num`) THEN
    ASM_SIMP_TAC[RH_PL_SMUL_APPLY; RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY;
                    RH_PL_NEG_APPLY] THEN
    ASM_SMT_TAC[FUN_EQ_THM]]);;

let RH_RESONANCE_TANGENT_SPLIT_EXISTS_REP = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)
        ==> ?y. y IN ring_carrier (rh_resonance_tangent_vec r n) /\
                (rh_resonance_tangent_ready q p iota has n i x
                 ==> rh_resonance_tangent_tight p l has i n y
                       (rh_resonance_tangent_zone p l i) /\
                     rh_resonance_tangent_high p has n
                       (ring_sub (rh_resonance_tangent_vec r n)
                                 (rh_resonance_tangent_lift iota n x) y)
                       (rh_resonance_tangent_strip p l i) /\
                     (!b. b IN rh_resonance_params_bin p /\
                          rh_resonance_tangent_high p has n
                            (rh_resonance_tangent_lift iota n x)
                            (rh_resonance_tangent_off p b)
                          ==> rh_resonance_tangent_high p has n y
                                (rh_resonance_tangent_off p b)))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `rh_resonance_tangent_ready q p (iota:(E->int)->A) has n i x`
  THENL
   [ALL_TAC;
    EXISTS_TAC `ring_0 (rh_resonance_tangent_vec (r:A ring) n)` THEN
    ASM_REWRITE_TAC[RING_0]] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[rh_resonance_tangent_ready]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f:real^2->real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `rh_resonance_tangent_lift (iota:(E->int)->A) n x IN
                ring_carrier (rh_resonance_tangent_vec (r:A ring) n)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LIFT_HOM) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
                `has:A->(real^2->real)->bool`; `p:num#real`; `n:num`;
                `rh_resonance_tangent_lift (iota:(E->int)->A) n x`]
         RH_RESONANCE_TANGENT_SPLIT_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:real^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "comb"))) THEN
  MP_TAC(SPECL [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
                `has:A->(real^2->real)->bool`; `p:num#real`; `l:real#real#real`;
                `i:num`; `n:num`; `x:num->E->int`;
                `\P:real^2. max (f P) (rh_resonance_tangent_cap p S P)`]
         RH_RESONANCE_TANGENT_SPLIT_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_DEEP_SUP; rh_resonance_tangent_high];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->A` (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  EXISTS_TAC `y:num->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!P:real^2. &0 <= rh_resonance_tangent_cap p S P /\
                           rh_resonance_tangent_cap p S P <=
                           max (f P) (rh_resonance_tangent_cap p S P)`
  (LABEL_TAC "cap") THENL
   [REWRITE_TAC[RH_RESONANCE_TANGENT_CAP_NONNEG] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_resonance_tangent_tight] THEN
    RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_MONO THEN
    EXISTS_TAC `\P:real^2. max (f P) (rh_resonance_tangent_cap p S P) +
                  max (&0) (rh_resonance_tangent_penalty p l i P)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:real^2` THEN
    TRANS_TAC REAL_LE_TRANS `f(P:real^2) + max (&0) (rh_resonance_tangent_penalty p l i P)` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    ASM_CASES_TAC
     `f(P:real^2) + max (&0) (rh_resonance_tangent_penalty p l i P) <
      rh_resonance_tangent_aff p l i P + rh_resonance_params_zeta p` THENL
     [MP_TAC(SPECL [`q:num`; `p:num#real`; `l:real#real#real`; `i:num`;
                    `P:real^2`; `f(P:real^2):real`] RH_RESONANCE_TANGENT_LOCATE) THEN
      ASM_SMT_TAC[RH_RESONANCE_TANGENT_ASK_ON];
      ASM_SMT_TAC[RH_RESONANCE_TANGENT_ASK_LE]];
    ASM_SMT_TAC[rh_resonance_tangent_high; RH_RESONANCE_TANGENT_DEEP_MONO;
      RH_RESONANCE_TANGENT_VEC_RING; RH_RESONANCE_TANGENT_CAP_ON;
      RH_RESONANCE_TANGENT_STRIP_PENALTY; RH_RESONANCE_TANGENT_CAP_OFF];
    ASM_SMT_TAC[rh_resonance_tangent_high; RH_RESONANCE_TANGENT_DEEP_MONO;
      RH_RESONANCE_TANGENT_CAP_ON; RH_RESONANCE_TANGENT_CAP_OFF]]);;

let RH_RESONANCE_TANGENT_SPLIT_LIFT_IN = prove
 (`!q (Es:E->bool) (r:A ring) iota has n x.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)
        ==> rh_resonance_tangent_lift iota n x IN
            ring_carrier (rh_resonance_tangent_vec r n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LIFT_HOM) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let RH_RESONANCE_TANGENT_SPLIT_RING_LEMMA = prove
 (`!(r:A ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_sub r (ring_sub r a b) (ring_sub r c d) =
            ring_sub r (ring_sub r a c) (ring_sub r b d) /\
            ring_sub r a (ring_sub r a b) = b /\
            ring_sub r (ring_sub r a c) (ring_sub r a b) = ring_sub r b c`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RH_RESONANCE_TANGENT_SPLIT_DEEP_SUB4 = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n a b c d f.
        rh_probes_depth q Es r iota has /\
        a IN ring_carrier (rh_resonance_tangent_vec r n) /\
        b IN ring_carrier (rh_resonance_tangent_vec r n) /\
        c IN ring_carrier (rh_resonance_tangent_vec r n) /\
        d IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n
          (ring_sub (rh_resonance_tangent_vec r n) a c) f /\
        rh_resonance_tangent_deep p has n
          (ring_sub (rh_resonance_tangent_vec r n) b d) f
        ==> rh_resonance_tangent_deep p has n
              (ring_sub (rh_resonance_tangent_vec r n)
                 (ring_sub (rh_resonance_tangent_vec r n) a b)
                 (ring_sub (rh_resonance_tangent_vec r n) c d)) f`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_SPLIT_RING_LEMMA; RH_RESONANCE_TANGENT_DEEP_SUB;
    RH_RESONANCE_TANGENT_VEC_RING]);;

let RH_RESONANCE_TANGENT_SPLIT_DEEP_CANCEL = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n a b c f.
        rh_probes_depth q Es r iota has /\
        a IN ring_carrier (rh_resonance_tangent_vec r n) /\
        b IN ring_carrier (rh_resonance_tangent_vec r n) /\
        c IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n
          (ring_sub (rh_resonance_tangent_vec r n) a c) f /\
        rh_resonance_tangent_deep p has n
          (ring_sub (rh_resonance_tangent_vec r n) a b) f
        ==> rh_resonance_tangent_deep p has n
              (ring_sub (rh_resonance_tangent_vec r n) b c) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_resonance_tangent_vec (r:A ring) n`; `a:num->A`;
                 `b:num->A`; `c:num->A`; `c:num->A`]
         RH_RESONANCE_TANGENT_SPLIT_RING_LEMMA) THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_DEEP_SUB; RH_RESONANCE_TANGENT_VEC_RING]);;

let RH_RESONANCE_TANGENT_SPLIT_DEEP_BACK = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n a b f.
        rh_probes_depth q Es r iota has /\
        a IN ring_carrier (rh_resonance_tangent_vec r n) /\
        b IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n a f /\
        rh_resonance_tangent_deep p has n
          (ring_sub (rh_resonance_tangent_vec r n) a b) f
        ==> rh_resonance_tangent_deep p has n b f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_resonance_tangent_vec (r:A ring) n`; `a:num->A`;
                 `b:num->A`; `b:num->A`; `b:num->A`]
         RH_RESONANCE_TANGENT_SPLIT_RING_LEMMA) THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_DEEP_SUB; RH_RESONANCE_TANGENT_VEC_RING]);;

let RH_RESONANCE_TANGENT_SPLIT_REP_SPEC = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)
        ==> rh_resonance_tangent_rep q r iota has p l i n x IN
              ring_carrier (rh_resonance_tangent_vec r n) /\
            (rh_resonance_tangent_ready q p iota has n i x
             ==> rh_resonance_tangent_tight p l has i n
                   (rh_resonance_tangent_rep q r iota has p l i n x)
                   (rh_resonance_tangent_zone p l i) /\
                 rh_resonance_tangent_high p has n
                   (rh_resonance_tangent_rem q r iota has p l i n x)
                   (rh_resonance_tangent_strip p l i) /\
                 (!b. b IN rh_resonance_params_bin p /\
                      rh_resonance_tangent_high p has n
                        (rh_resonance_tangent_lift iota n x)
                        (rh_resonance_tangent_off p b)
                      ==> rh_resonance_tangent_high p has n
                            (rh_resonance_tangent_rep q r iota has p l i n x)
                            (rh_resonance_tangent_off p b)))`,
  ASM_SMT_TAC[rh_resonance_tangent_rem; rh_resonance_tangent_rep;
              RH_RESONANCE_TANGENT_SPLIT_EXISTS_REP]);;

let RH_RESONANCE_TANGENT_REP_IN = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)
        ==> rh_resonance_tangent_rep q r iota has p l i n x IN
            ring_carrier (rh_resonance_tangent_vec r n) /\
            rh_resonance_tangent_rem q r iota has p l i n x IN
            ring_carrier (rh_resonance_tangent_vec r n)`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_SPLIT_REP_SPEC; rh_resonance_tangent_rem;
              RH_RESONANCE_TANGENT_VEC_RING; RH_RESONANCE_TANGENT_SPLIT_LIFT_IN]);;

let RH_RESONANCE_TANGENT_READY_TIGHT = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_ready q p iota has n i x
        ==> rh_resonance_tangent_tight p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n x)
              (rh_resonance_tangent_zone p l i)`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_SPLIT_REP_SPEC]);;

let RH_RESONANCE_TANGENT_READY_REM_HIGH = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_ready q p iota has n i x
        ==> rh_resonance_tangent_high p has n
              (rh_resonance_tangent_rem q r iota has p l i n x)
              (rh_resonance_tangent_strip p l i)`,
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_SPLIT_REP_SPEC]);;

let RH_RESONANCE_TANGENT_READY_HIGH_OFF = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x b.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_ready q p iota has n i x /\
        b IN rh_resonance_params_bin p /\
        rh_resonance_tangent_high p has n (rh_resonance_tangent_lift iota n x)
          (rh_resonance_tangent_off p b)
        ==> rh_resonance_tangent_high p has n
              (rh_resonance_tangent_rep q r iota has p l i n x)
              (rh_resonance_tangent_off p b)`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_SPLIT_REP_SPEC]);;

let RH_RESONANCE_TANGENT_READY_REM_OFF = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x b.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_ready q p iota has n i x /\
        b IN rh_resonance_params_bin p /\
        rh_resonance_tangent_high p has n (rh_resonance_tangent_lift iota n x)
          (rh_resonance_tangent_off p b)
        ==> rh_resonance_tangent_high p has n
              (rh_resonance_tangent_rem q r iota has p l i n x)
              (rh_resonance_tangent_off p b)`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_READY_HIGH_OFF; rh_resonance_tangent_rem;
              rh_resonance_tangent_high; RH_RESONANCE_TANGENT_DEEP_SUB;
              RH_RESONANCE_TANGENT_SPLIT_LIFT_IN; RH_RESONANCE_TANGENT_REP_IN]);;

let RH_RESONANCE_TANGENT_READY_TIGHTEN = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x S.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_ready q p iota has n i x /\
        rh_resonance_tangent_high p has n (rh_resonance_tangent_lift iota n x)
          (rh_resonance_tangent_zone p l i DIFF S)
        ==> rh_resonance_tangent_tight p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n x)
              (rh_resonance_tangent_zone p l i INTER S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_resonance_tangent_high p has n
                  (rh_resonance_tangent_rem q (r:A ring) (iota:(E->int)->A)
                     has p l i n x)
                  (rh_resonance_tangent_zone p l i DIFF S)`
  ASSUME_TAC THENL
   [RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_HIGH_RESTRICT THEN
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_READY_REM_HIGH; RH_RESONANCE_TANGENT_ZONE_STRIP;
      RH_RESONANCE_TANGENT_REP_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_resonance_tangent_high; RH_RESONANCE_TANGENT_SPLIT_DEEP_BACK;
    rh_resonance_tangent_rem; RH_RESONANCE_TANGENT_TIGHT_CUT; RH_RESONANCE_TANGENT_ZONE_PAID;
      RH_RESONANCE_TANGENT_SPLIT_LIFT_IN; rh_resonance_tangent_ready;
        RH_RESONANCE_TANGENT_REP_IN; RH_RESONANCE_TANGENT_READY_TIGHT]);;

(* ------------------------------------------------------------------------- *)
(* Linear relations.                                                         *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_models = new_definition
 `rh_resonance_tangent_models (r:A ring) (iota:(E->int)->A)
      (has:A->(real^2->real)->bool) (p:num#real) (l:real#real#real)
      (i:num) (n:num) (x:num->E->int) (y:num->A) <=>
    rh_resonance_tangent_tight p l has i n y (rh_resonance_tangent_zone p l i) /\
    rh_resonance_tangent_high p has n
      (ring_sub (rh_resonance_tangent_vec r n)
                (rh_resonance_tangent_lift iota n x) y)
      (rh_resonance_tangent_zone p l i)`;;

let RH_RESONANCE_TANGENT_READY_MODELS = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_ready q p iota has n i x
        ==> rh_resonance_tangent_models r iota has p l i n x
              (rh_resonance_tangent_rep q r iota has p l i n x)`,
  ASM_SMT_TAC[rh_resonance_tangent_models; RH_RESONANCE_TANGENT_REP_IN;
              RH_RESONANCE_TANGENT_READY_REM_HIGH; RH_RESONANCE_TANGENT_READY_TIGHT;
              rh_resonance_tangent_rem; RH_RESONANCE_TANGENT_HIGH_RESTRICT;
              RH_RESONANCE_TANGENT_ZONE_STRIP]);;

let RH_RESONANCE_TANGENT_MODELS_SUB = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x x' y y'.
        rh_probes_depth q Es r iota has /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        x' IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y' IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_models r iota has p l i n x y /\
        rh_resonance_tangent_models r iota has p l i n x' y'
        ==> rh_resonance_tangent_models r iota has p l i n
              (ring_sub (rh_resonance_tangent_sig_ring q Es n) x x')
              (ring_sub (rh_resonance_tangent_vec r n) y y')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_tangent_models] THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_TIGHT_SUB]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LIFT_HOM) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; rh_resonance_tangent_high;
    RH_RESONANCE_TANGENT_SPLIT_DEEP_SUB4; RH_RESONANCE_TANGENT_SPLIT_LIFT_IN]);;

let RH_RESONANCE_TANGENT_MODELS_SUM = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n (s:I->bool) x y.
        rh_probes_depth q Es r iota has /\ FINITE s /\
        (!a. a IN s
             ==> x a IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
                 y a IN ring_carrier (rh_resonance_tangent_vec r n) /\
                 rh_resonance_tangent_models r iota has p l i n (x a) (y a))
        ==> rh_resonance_tangent_models r iota has p l i n
              (ring_sum (rh_resonance_tangent_sig_ring q Es n) s x)
              (ring_sum (rh_resonance_tangent_vec r n) s y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_resonance_tangent_models] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hyp"))) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_TIGHT_SUM]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LIFT_HOM) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL [`x:I->num->E->int`; `s:I->bool`] o
             MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SMT_TAC[RING_SUM_SUB; o_THM; rh_resonance_tangent_high; RH_RESONANCE_TANGENT_DEEP_SUM;
    RH_RESONANCE_TANGENT_VEC_RING; RH_RESONANCE_TANGENT_SPLIT_LIFT_IN]);;

let RH_RESONANCE_TANGENT_READY_CONG = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l i n x y.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_ready q p iota has n i x /\
        rh_resonance_tangent_models r iota has p l i n x y
        ==> rh_resonance_tangent_cong r p l has i n
              (rh_resonance_tangent_rep q r iota has p l i n x) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_REP_IN) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_resonance_tangent_models]) THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_TIGHT_PATCH THEN
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_ZONE_PAID; rh_resonance_tangent_high;
    RH_RESONANCE_TANGENT_SPLIT_DEEP_CANCEL; RH_RESONANCE_TANGENT_SPLIT_LIFT_IN;
      rh_resonance_tangent_ready; RH_RESONANCE_TANGENT_READY_MODELS; rh_resonance_tangent_models]);;
