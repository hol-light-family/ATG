(* ========================================================================= *)
(* Free extensions of Bose worlds. A future extension of a Bose world adds   *)
(* masks at zero cost (a path of budget 0); a mask with strictly             *)
(* subordinate profile is free. Reaches split along two penalties, one of    *)
(* which is nonpositive at each point, and reaches multiply, after passing   *)
(* to a future extension (decompose into finite sums of tap reaches).        *)
(*                                                                           *)
(*   rh_probes_future r W V e          V is a future extension of W along e  *)
(*   RH_PROBES_FUTURE_REFL, RH_PROBES_FUTURE_TRANS  identity, composition    *)
(*   RH_PROBES_REACH_SPLIT, RH_PROBES_REACH_MUL     reaches split, multiply  *)
(*                                                                           *)
(* Encoding (RH/rh_activation_gain_path.ml,                                  *)
(* RH/rh_reflection_probes_reach.ml).                                        *)
(* - The coefficient ring is r:A ring; Bose worlds are W:(A)rh_bose with     *)
(*   rows a set of idx, so that the future extensions of the conclusions     *)
(*   are existentials over V:(A)rh_bose and e:idx->idx; that V is a valid    *)
(*   system is the conjunct rh_bose r V. rh_probes_future r W V e is         *)
(*   rh_bose_path r W V e (&0); the identity is I and the composition is     *)
(*   d o e.                                                                  *)
(* - Signals are elements of rh_bose_signals r W; the renaming of a signal   *)
(*   along e is rh_signal_rename r (rh_bose_l W) e x; differences and        *)
(*   products are ring_sub, ring_mul of the signal rings; the value of       *)
(*   p:pl at P is rh_pl_fun p P; the two precisions are eps and dl.          *)
(* - RH_PROBES_FUTURE_MASK and RH_PROBES_REACH_DECOMPOSE are internal.       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_reach.ml";;
needs "RH/rh_activation_gain_path.ml";;
needs "RH/rh_pressure_mask_read.ml";;
needs "RH/rh_pressure_mask_approx.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Future extensions.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_probes_future = new_definition
 `rh_probes_future (r:A ring) (W:(A)rh_bose) (V:(A)rh_bose) (e:idx->idx) <=>
    rh_bose_path r W V e (&0)`;;

let RH_PROBES_FUTURE_REFL = prove
 (`!(r:A ring) (W:(A)rh_bose). rh_probes_future r W W I`,
  ASM_SIMP_TAC[rh_probes_future; RH_BOSE_PATH_RULES; REAL_LE_REFL]);;

let RH_PROBES_FUTURE_TRANS = prove
 (`!(r:A ring) (W:(A)rh_bose) (V:(A)rh_bose) (U:(A)rh_bose) e d.
        rh_probes_future r W V e /\ rh_probes_future r V U d
        ==> rh_probes_future r W U (d o e)`,
  ASM_SMT_TAC[rh_probes_future; RH_BOSE_PATH_RULES]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: RH_PROBES_FUTURE_MASK, RH_PROBES_REACH_RELAX,           *)
(* RH_PROBES_REACH_SUM, RH_PROBES_TAP_REACH_REACH, RH_PROBES_TAP_REACH_MUL   *)
(* and RH_PROBES_REACH_DECOMPOSE (the decomposition of a reach into          *)
(* finitely many tap reaches after applying one mask).                       *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_FUTURE_INTEGRAL_ZERO = prove
 (`!t. rh_bose_integral t (\x:real^2. &0) = &0`,
  REWRITE_TAC[rh_bose_integral; REAL_MUL_RZERO; LIFT_NUM; INTEGRAL_0;
              DROP_VEC; COND_ID]);;

let RH_PROBES_FUTURE_MASK = prove
 (`!(r:A ring) (W:(A)rh_bose) M x (v:pl).
        rh_mask_valid M /\ x IN ring_carrier (rh_bose_signals r W) /\
        rh_bose_read r W x v /\
        (!P. rh_pl_fun (rh_mask_profile M) P < rh_pl_fun v P)
        ==> rh_probes_future r W (rh_bose_mask r W M x) ixinl`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_probes_future] THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC_ALL RH_BOSE_PATH_RULES))) THEN
  EXISTS_TAC `v:pl` THEN ASM_SMT_TAC[RH_PROBES_FUTURE_INTEGRAL_ZERO; FUN_EQ_THM]);;

let RH_PROBES_TAP_REACH_REACH = prove
 (`!(r:A ring) (W:(A)rh_bose) x f e.
        rh_probes_tap_reach r W x f e ==> rh_probes_reach r W x f e`,
  REWRITE_TAC[rh_probes_tap_reach; rh_probes_reach] THEN
  MESON_TAC[RH_BOSE_TAPPED_READ]);;

let RH_PROBES_REACH_RELAX = prove
 (`!(r:A ring) (W:(A)rh_bose) x f e d.
        rh_probes_reach r W x f e /\ e <= d ==> rh_probes_reach r W x f d`,
  ASM_SMT_TAC[rh_probes_reach]);;

let RH_PROBES_REACH_SUM = prove
 (`!(r:A ring) (W:(A)rh_bose) (s:K->bool) z f e.
        rh_bose r W /\ FINITE s /\
        (!i. i IN s ==> z i IN ring_carrier (rh_bose_signals r W) /\
                        rh_probes_reach r W (z i) f e)
        ==> rh_probes_reach r W (ring_sum (rh_bose_signals r W) s z) f e`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; RH_PROBES_REACH_ZERO; RH_PROBES_REACH_ADD_SAME;
    RING_SUM]);;

let RH_PROBES_TAP_REACH_MUL = prove
 (`!(r:A ring) (W:(A)rh_bose) x y (f:real^2->real) g k e d.
        rh_probes_tap_reach r W x f e /\ rh_probes_tap_reach r W y g d /\
        (!P Q. k (P + Q) <= f P + g Q)
        ==> rh_probes_tap_reach r W (ring_mul (rh_bose_signals r W) x y) k
                                (e + d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_probes_tap_reach] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `v:pl` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hv")))
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u:pl` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hu")))
      (LABEL_TAC "hk"))) THEN
  SUBGOAL_THEN `rh_pl_finite_conv v u` ASSUME_TAC THENL
   [REWRITE_TAC[rh_pl_finite_conv] THEN EXISTS_TAC `--(e + d):real` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `rh_pl_conv v u` THEN ASM_SMT_TAC[RH_BOSE_TAPPED_MUL; RH_PL_FINITE_CONV_ATTAIN]);;

let RH_PROBES_REACH_DECOMPOSE = prove
 (`!(r:A ring) (W:(A)rh_bose) x (f:real^2->real) eps dl (k:B->bool) (p:B->pl).
        rh_bose r W /\ x IN ring_carrier (rh_bose_signals r W) /\
        rh_probes_reach r W x f eps /\ eps < dl /\
        FINITE k /\ ~(k = {}) /\
        (!P. ?i. i IN k /\ rh_pl_fun (p i) P <= &0)
        ==> ?(V:(A)rh_bose) e (s:idx->bool) (z:idx->idx->(idx->num)->A)
             (grp:idx->B).
              rh_bose r V /\ rh_probes_future r W V e /\ FINITE s /\
              (!c. c IN s
                   ==> z c IN ring_carrier (rh_bose_signals r V) /\
                       grp c IN k /\
                       rh_probes_tap_reach r V (z c)
                         (\P. f P + rh_pl_fun (p (grp c)) P) dl) /\
              ring_sum (rh_bose_signals r V) s z =
              rh_signal_rename r (rh_bose_l W) e x`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> c ==> a /\ b /\ d ==> e`] THEN
  REWRITE_TAC[rh_probes_reach] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`W:(A)rh_bose`; `I:idx->idx`; `{}:idx->bool`;
      `(\c. ring_0 (rh_bose_signals r (W:(A)rh_bose))):idx->idx->(idx->num)->A`;
      `(\c. @i. (i:B) IN k):idx->B`] THEN
    ASM_SMT_TAC[RH_PROBES_FUTURE_REFL; FINITE_EMPTY; RING_SUM_CLAUSES;
      RH_SIGNAL_RENAME_ID; rh_bose_signals];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:pl` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hv"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hp")))))) THEN
  MP_TAC(ISPECL [`k:B->bool`;
                 `\i:B. rh_pl_add v (rh_pl_sup (p i) rh_pl_zero)`;
                 `dl - eps:real`] RH_MASK_EXISTS_APPROX) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:rh_mask` (X_CHOOSE_THEN `grp:idx->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "hlo") (LABEL_TAC "hhi")))))) THEN
  SUBGOAL_THEN `!P. rh_pl_fun (rh_mask_profile M) P < rh_pl_fun v P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PL_ADD_APPLY; RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY];
    ALL_TAC] THEN
  ABBREV_TAC `V = rh_bose_mask r (W:(A)rh_bose) M x` THEN
  SUBGOAL_THEN `rh_bose r (V:(A)rh_bose)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN MATCH_MP_TAC RH_BOSE_MASK THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_mask_applied r M (V:(A)rh_bose) ixinr
      (rh_signal_rename r (rh_bose_l (W:(A)rh_bose)) ixinl (x:idx->(idx->num)->A))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_APPLIED_MASK];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`V:(A)rh_bose`; `ixinl`; `ixoption (rh_mask_y M)`;
    `rh_mask_share r (rh_bose_l (V:(A)rh_bose)) (rh_bose_x V) M ixinr
       (rh_signal_rename r (rh_bose_l (W:(A)rh_bose)) ixinl (x:idx->(idx->num)->A))`;
    `grp:idx->B`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PROBES_FUTURE_MASK];
    ASM_SMT_TAC[TR_BASIC_FINITE_IXOPTION; rh_mask_valid];
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_READ_SIGNAL; RH_BOSE_TAPPED_READ; RH_MASK_APPLIED_TAPPED_SHARE];
      ASM_SIMP_TAC[];
      REWRITE_TAC[rh_probes_tap_reach] THEN
      EXISTS_TAC `rh_mask_clause M c` THEN ASM_SMT_TAC[RH_PL_ADD_APPLY; RH_PL_SUP_APPLY;
        RH_PL_ZERO_APPLY; RH_MASK_APPLIED_TAPPED_SHARE]];
    ASM_SMT_TAC[rh_bose_signals; RH_MASK_SUM_SHARE; rh_mask_applied;
      RING_HOMOMORPHISM_IN_CARRIER; RH_PROBES_REACH_RENAME_HOM; RH_BOSE_EMBEDS_MASK]]);;

(* ------------------------------------------------------------------------- *)
(* Splitting and multiplying reaches.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_REACH_SPLIT = prove
 (`!(r:A ring) (W:(A)rh_bose) (x:idx->(idx->num)->A) (f:real^2->real)
    (eps:real) (dl:real) (lp:pl) (rp:pl).
        rh_bose r W /\ x IN ring_carrier (rh_bose_signals r W) /\
        rh_probes_reach r W x f eps /\ eps < dl /\
        (!P. min (rh_pl_fun lp P) (rh_pl_fun rp P) <= &0)
        ==> ?(V:(A)rh_bose) e.
              rh_bose r V /\ rh_probes_future r W V e /\
              ?y. y IN ring_carrier (rh_bose_signals r V) /\
                  rh_probes_reach r V y (\P. f P + rh_pl_fun lp P) dl /\
                  rh_probes_reach r V
                    (ring_sub (rh_bose_signals r V)
                       (rh_signal_rename r (rh_bose_l W) e x) y)
                    (\P. f P + rh_pl_fun rp P) dl`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `W:(A)rh_bose`; `x:idx->(idx->num)->A`;
                 `f:real^2->real`; `eps:real`; `dl:real`; `(:bool)`;
                 `\b:bool. if b then (lp:pl) else rp`]
    RH_PROBES_REACH_DECOMPOSE) THEN
  ASM_REWRITE_TAC[FINITE_BOOL; UNIV_NOT_EMPTY; IN_UNIV] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`V:(A)rh_bose`; `e:idx->idx`] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_sum (rh_bose_signals r (V:(A)rh_bose))
                {c | c IN s /\ grp c} (z:idx->idx->(idx->num)->A)` THEN
  REWRITE_TAC[RING_SUM] THEN
  MP_TAC(ISPECL [`rh_bose_signals r (V:(A)rh_bose)`; `s:idx->bool`;
                 `grp:idx->bool`; `z:idx->idx->(idx->num)->A`;
                 `z:idx->idx->(idx->num)->A`] RING_SUM_CASES) THEN
  ASM_REWRITE_TAC[COND_ID; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_SUM; RING_RULE `ring_sub r (ring_add r (a:A) b) a = b`] THEN
  CONJ_TAC THEN MATCH_MP_TAC RH_PROBES_REACH_SUM THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_PROBES_TAP_REACH_REACH]);;

let RH_PROBES_REACH_MUL = prove
 (`!(r:A ring) (W:(A)rh_bose) (x:idx->(idx->num)->A) y (f:real^2->real)
    (g:real^2->real) (k:real^2->real) (eps:real) (dl:real).
        rh_bose r W /\ x IN ring_carrier (rh_bose_signals r W) /\
        y IN ring_carrier (rh_bose_signals r W) /\
        rh_probes_reach r W x f eps /\ rh_probes_reach r W y g eps /\
        eps < dl / &2 /\
        (!P Q:real^2. k (P + Q) <= f P + g Q)
        ==> ?(V:(A)rh_bose) e.
              rh_bose r V /\ rh_probes_future r W V e /\
              rh_probes_reach r V
                (rh_signal_rename r (rh_bose_l W) e
                   (ring_mul (rh_bose_signals r W) x y))
                k dl`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `W:(A)rh_bose`; `x:idx->(idx->num)->A`;
                 `f:real^2->real`; `eps:real`; `dl / &2`; `{0}`;
                 `\i:num. rh_pl_zero`] RH_PROBES_REACH_DECOMPOSE) THEN
  ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; IN_SING; RH_PL_ZERO_APPLY; REAL_ADD_RID;
    ETA_AX; REAL_LE_REFL; EXISTS_REFL; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (ASSUME_TAC o SYM))))) THEN
  SUBGOAL_THEN
   `rh_bose_embeds r (W:(A)rh_bose) V e /\
    rh_bose_l (V:(A)rh_bose) = rh_bose_l W /\
    ring_homomorphism (rh_bose_signals r W,rh_bose_signals r V)
                      (rh_signal_rename r (rh_bose_l W) e) /\
    rh_signal_rename r (rh_bose_l W) e (y:idx->(idx->num)->A) IN
    ring_carrier (rh_bose_signals r V) /\
    rh_probes_reach r V (rh_signal_rename r (rh_bose_l W) e y) g eps`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_EMBEDS; rh_probes_future; rh_bose_embeds;
      RH_PROBES_REACH_RENAME_HOM; RING_HOMOMORPHISM_IN_CARRIER;
      RH_PROBES_REACH_RENAME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:(A)rh_bose`;
                 `rh_signal_rename r (rh_bose_l (W:(A)rh_bose)) (e:idx->idx)
                    (y:idx->(idx->num)->A)`;
                 `g:real^2->real`; `eps:real`; `dl / &2`; `{0}`;
                 `\i:num. rh_pl_zero`] RH_PROBES_REACH_DECOMPOSE) THEN
  ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; IN_SING; RH_PL_ZERO_APPLY; REAL_ADD_RID;
    ETA_AX; REAL_LE_REFL; EXISTS_REFL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`U:(A)rh_bose`; `d:idx->idx`; `s':idx->bool`;
    `w:idx->idx->(idx->num)->A`; `grp':idx->num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (ASSUME_TAC o SYM))))) THEN
  SUBGOAL_THEN
   `rh_bose_embeds r (V:(A)rh_bose) U d /\
    ring_homomorphism (rh_bose_signals r V,rh_bose_signals r (U:(A)rh_bose))
                      (rh_signal_rename r (rh_bose_l (W:(A)rh_bose)) d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_PATH_EMBEDS; rh_probes_future;
      RH_PROBES_REACH_RENAME_HOM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`U:(A)rh_bose`; `(d:idx->idx) o (e:idx->idx)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RH_PROBES_FUTURE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_signal_rename r (rh_bose_l (W:(A)rh_bose)) ((d:idx->idx) o (e:idx->idx))
      (ring_mul (rh_bose_signals r W) x y) =
    ring_sum (rh_bose_signals r (U:(A)rh_bose)) s
      (\c. ring_sum (rh_bose_signals r U) s'
             (\c'. ring_mul (rh_bose_signals r U)
                     (rh_signal_rename r (rh_bose_l W) d
                        ((z:idx->idx->(idx->num)->A) c))
                     ((w:idx->idx->(idx->num)->A) c')))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; GSYM(REWRITE_RULE[GSYM rh_bose_signals] (ISPECL [`r:A ring`;
      `rh_bose_l (W:(A)rh_bose)`; `rh_bose_x (W:(A)rh_bose)`] RH_SIGNAL_RENAME_RENAME));
      RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUM; RING_SUM] THEN
    ASM_SMT_TAC[RING_SUM_RMUL; o_THM; RING_HOMOMORPHISM_IN_CARRIER; RING_SUM_EQ;
      RING_SUM_LMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_PROBES_REACH_SUM THEN ASM_REWRITE_TAC[RING_SUM] THEN
  X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_PROBES_REACH_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c':idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(c:idx) IN s`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(c':idx) IN s'`)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_HOMOMORPHISM_IN_CARRIER] THEN
  MATCH_MP_TAC RH_PROBES_TAP_REACH_REACH THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `dl = dl / &2 + dl / &2`] THEN
  MATCH_MP_TAC RH_PROBES_TAP_REACH_MUL THEN
  MAP_EVERY EXISTS_TAC [`f:real^2->real`; `g:real^2->real`] THEN
  ASM_SMT_TAC[RH_PROBES_TAP_REACH_RENAME]);;
