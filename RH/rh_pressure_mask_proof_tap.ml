(* ========================================================================= *)
(* The cost of adding taps starting from an arbitrary read, for the proof    *)
(* of the mask theorem (RH_BOSE_INSERTION_SETUP_TAPS). Flattening the read   *)
(* derivation gives a pool of summands; perturbing their placement           *)
(* intercepts and applying the path bound                                    *)
(* (RH_BOSE_INSERTION_SETUP_PATH_BOUND) at g - e, then letting e tend to 0,  *)
(* gives the bound by the Bose integral of the excess of the tap envelope    *)
(* over the read profile g.                                                  *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_proof_path.ml,                              *)
(* RH/rh_pressure_pl_perturb.ml).                                            *)
(*  - The read is rh_bose_read r TT z g; the added taps Js are a FINITE      *)
(*    nonempty set of idx; the system is valid with FINITE labels and rows,  *)
(*    z and w in their rings. The tap envelope and the excess integral are   *)
(*    as in RH/rh_pressure_mask_proof_scalar.ml.                             *)
(*  - The pool is given by RH_BOSE_INSERTION_TAP_POOL, the summands on a     *)
(*    FINITE set of idx; the paths (the nonempty sets of summands with sum   *)
(*    z) are coded by RH_BOSE_INSERTION_TAP_SUBSET_CODE. The limit is taken  *)
(*    by the explicit estimate RH_BOSE_INSERTION_TAP_EXCESS_APPROX (the      *)
(*    excess over g - e exceeds the excess over g by at most e C for small   *)
(*    e) and the elementary limits RH_BOSE_INSERTION_TAP_REAL_LIMIT,         *)
(*    _TAP_EREAL_LIMIT.                                                      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_mask_proof_path.ml";;
needs "RH/rh_pressure_pl_perturb.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_INSERTION_TAP_SUM_IMAGE = prove
 (`!(r:A ring) s (x1:idx->A) x2.
        ring_sum r (IMAGE ixinl s) (ixcase x1 x2) = ring_sum r s x1 /\
        ring_sum r (IMAGE ixinr s) (ixcase x1 x2) = ring_sum r s x2`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN
  (W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUM_IMAGE (lhand w))) THEN
   ANTS_TAC THENL [MESON_TAC[TR_BASIC_IXSUM_INJ]; DISCH_THEN SUBST1_TAC] THEN
   AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; TR_BASIC_IXCASE]));;

let RH_BOSE_INSERTION_TAP_SUM_IXSUM = prove
 (`!(r:A ring) s1 s2 (x1:idx->A) x2.
        FINITE s1 /\ FINITE s2
        ==> ring_sum r (IMAGE ixinl s1 UNION IMAGE ixinr s2) (ixcase x1 x2) =
            ring_add r (ring_sum r s1 x1) (ring_sum r s2 x2)`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUM_UNION (lhand w))) THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE; TR_BASIC_IXSUM_INJ;
              RH_BOSE_INSERTION_TAP_SUM_IMAGE]);;

let RH_BOSE_INSERTION_TAP_POOL = prove
 (`!(r:A ring) TT z g.
        rh_bose r TT /\ rh_bose_read r TT z g
        ==> ?(Ys:idx->bool) x rw.
              FINITE Ys /\
              (!y. y IN Ys ==> rh_bose_taps r TT (x y) (rw y)) /\
              !p. ?s. s SUBSET Ys /\ ~(s = {}) /\
                      ring_sum (rh_bose_signals r TT) s x = z /\
                      !y. y IN s ==> rh_pl_fun g p <= rh_pair_eval (rw y) p`,
  let PAIR_TAC =
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `Y1:idx->bool` (X_CHOOSE_THEN `u1:idx->idx->(idx->num)->A`
        (X_CHOOSE_THEN `r1:idx->real^(2,1)finite_sum` STRIP_ASSUME_TAC)))
      (X_CHOOSE_THEN `Y2:idx->bool` (X_CHOOSE_THEN `u2:idx->idx->(idx->num)->A`
        (X_CHOOSE_THEN `r2:idx->real^(2,1)finite_sum` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`ixsum Y1 Y2`; `ixcase (u1:idx->idx->(idx->num)->A) u2`;
                          `ixcase (r1:idx->real^(2,1)finite_sum) r2`] THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; RH_BOSE_INSERTION_EXT_FORALL_IXSUM;
                 TR_BASIC_IXCASE] THEN
    X_GEN_TAC `p:real^2` THEN REWRITE_TAC[RH_PL_SUP_APPLY] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `s2:idx->bool` STRIP_ASSUME_TAC o SPEC `p:real^2` o
      check (free_in `Y2:idx->bool` o concl)) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `s1:idx->bool` STRIP_ASSUME_TAC o SPEC `p:real^2` o
      check (free_in `Y1:idx->bool` o concl)) in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`g:pl`,`g:pl`) THEN
  SPEC_TAC(`z:idx->(idx->num)->A`,`z:idx->(idx->num)->A`) THEN
  MATCH_MP_TAC RH_BOSE_READ_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`{ixunit}`; `\y:idx. (z:idx->(idx->num)->A)`;
                          `\y:idx. (a:real^(2,1)finite_sum)`] THEN
    ASM_REWRITE_TAC[FINITE_SING] THEN
    X_GEN_TAC `p:real^2` THEN EXISTS_TAC `{ixunit}` THEN
    ASM_SMT_TAC[RING_SUM_SING; RH_PAIR_PL_APPLY;
      RH_BOSE_TAPS_SIGNAL];
    MAP_EVERY X_GEN_TAC [`x1:idx->(idx->num)->A`; `x2:idx->(idx->num)->A`;
                         `f1:pl`; `f2:pl`] THEN
    PAIR_TAC THEN
    EXISTS_TAC `IMAGE ixinl s1 UNION IMAGE ixinr (s2:idx->bool)` THEN
    ASM_SMT_TAC[FINITE_SUBSET; RH_BOSE_INSERTION_TAP_SUM_IXSUM; IN_IMAGE;
      TR_BASIC_IXINL_IN_IXSUM; IMAGE_EQ_EMPTY; TR_BASIC_IXCASE; RH_PL_INF_APPLY];
    MAP_EVERY X_GEN_TAC [`z:idx->(idx->num)->A`; `f1:pl`; `f2:pl`] THEN
    PAIR_TAC THEN
    ASM_CASES_TAC `rh_pl_fun f2 p <= rh_pl_fun f1 p` THENL
     [EXISTS_TAC `IMAGE ixinl (s1:idx->bool)` THEN
      ASM_SMT_TAC[RH_BOSE_INSERTION_TAP_SUM_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE;
        TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
      EXISTS_TAC `IMAGE ixinr (s2:idx->bool)` THEN
      ASM_SMT_TAC[RH_BOSE_INSERTION_TAP_SUM_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE;
        TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]];
    ASM_SMT_TAC[rh_pl_le]]);;

let RH_BOSE_INSERTION_TAP_EXCESS_APPROX = prove
 (`!t (f:pl) g.
        rh_pl_fun f (vec 0) < rh_pl_fun g (vec 0)
        ==> ?d C. &0 < d /\ d < rh_pl_fun g (vec 0) - rh_pl_fun f (vec 0) /\
                  !e. &0 < e /\ e <= d
                      ==> rh_bose_integral t
                            (\p. max (rh_pl_fun f p - (rh_pl_fun g p - e)) (&0)) <=
                          rh_bose_integral t
                            (\p. max (rh_pl_fun f p - rh_pl_fun g p) (&0)) + e * C`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `dd = (rh_pl_fun g (vec 0) - rh_pl_fun f (vec 0)) / &3` THEN
  SUBGOAL_THEN `&0 < dd` ASSUME_TAC THENL [EXPAND_TAC "dd" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `phk = rh_pl_inf (rh_pl_const (&1))
                      (rh_pl_smul (&1 / dd)
                         (rh_pl_sup (rh_pl_add (rh_pl_sub f g) (rh_pl_const (&2 * dd)))
                                    rh_pl_zero))` THEN
  SUBGOAL_THEN `!p. rh_pl_fun phk p =
                    min (&1) ((&1 / dd) *
                              max (rh_pl_fun f p - rh_pl_fun g p + &2 * dd) (&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PL_INF_APPLY; RH_PL_SMUL_APPLY; RH_PL_SUP_APPLY; RH_PL_ADD_APPLY;
     RH_PL_SUB_APPLY; RH_PL_CONST_APPLY; RH_PL_ZERO_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_bose_integrable t (rh_pl_fun phk)` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_PL_INTEGRABLE_BOSE THEN
    MP_TAC(ISPECL [`rh_pl_add (rh_pl_sub f g) (rh_pl_const (&2 * dd))`;
                   `rh_pl_zero`; `vec 0:real^2`] RH_PL_EVENTUALLY_LT) THEN
    REWRITE_TAC[RH_PL_ADD_APPLY; RH_PL_SUB_APPLY; RH_PL_CONST_APPLY;
                RH_PL_ZERO_APPLY; VECTOR_SUB_RZERO] THEN
    ANTS_TAC THENL [EXPAND_TAC "dd" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `p:real^2` THEN
    MATCH_MP_TAC MONO_IMP THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `max (rh_pl_fun f p - rh_pl_fun g p + &2 * dd) (&0) = &0`
    SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`dd:real`; `rh_bose_integral t (rh_pl_fun phk)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXPAND_TAC "dd" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `rh_bose_integral t (\p. max (rh_pl_fun f p - rh_pl_fun g p) (&0) + e *
    rh_pl_fun phk p)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_INTEGRAL_MONO THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\p. max (rh_pl_fun f p - (rh_pl_fun g p - e)) (&0)) =
        (\p. max (rh_pl_fun f p - rh_pl_fun (rh_pl_sub g (rh_pl_const e)) p) (&0))`
      SUBST1_TAC THENL
       [REWRITE_TAC[RH_PL_SUB_APPLY; RH_PL_CONST_APPLY]; ALL_TAC] THEN
      MATCH_MP_TAC RH_PL_INTEGRABLE_EXCESS THEN
      ASM_SMT_TAC[RH_PL_SUB_APPLY; RH_PL_CONST_APPLY];
      ASM_SIMP_TAC[RH_PRESSURE_MEASURE_HINGE_INTEGRABLE_ADD; RH_PL_INTEGRABLE_EXCESS;
        RH_BOSE_INSERTION_EXT_INTEGRABLE_CMUL; ETA_AX];
      X_GEN_TAC `p:real^2` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `rh_pl_fun f p - rh_pl_fun g p <= --dd` THENL
       [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV];
        SUBGOAL_THEN `min (&1) ((&1 / dd) *
                       max (rh_pl_fun f p - rh_pl_fun g p + &2 * dd) (&0)) = &1`
        SUBST1_TAC THENL
         [MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> min (&1) x = &1`) THEN
          ASM_SIMP_TAC[REAL_ARITH `&1 / d * x = x / d`; REAL_LE_RDIV_EQ] THEN
          ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC]]];
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
       RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD (lhand w))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_PL_INTEGRABLE_EXCESS; RH_BOSE_INSERTION_EXT_INTEGRABLE_CMUL; ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RH_BOSE_INSERTION_EXT_INTEGRAL_CMUL]]);;

let RH_BOSE_INSERTION_TAP_REAL_LIMIT = prove
 (`!p0 X C d. &0 < d /\ (!e. &0 < e /\ e <= d ==> p0 <= X + e * C)
              ==> p0 <= X`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `K = abs C + &1` THEN
  SUBGOAL_THEN `&0 < K /\ C <= K` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `e0 = (p0 - X) / (&2 * K)` THEN
  SUBGOAL_THEN `&0 < e0 /\ e0 * K = (p0 - X) / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e0" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < K` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `min d e0`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `min d e0 * C <= e0 * K` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `min d e0 * K` THEN
    ASM_SMT_TAC[REAL_LE_RMUL];
    ASM_REAL_ARITH_TAC]);;

let RH_BOSE_INSERTION_TAP_EREAL_LIMIT = prove
 (`!P a I0 C d (fe:real->real).
        &0 < d /\
        (!e. &0 < e /\ e <= d
             ==> lib_ereal_le P (lib_ereal_add a (lib_ereal (fe e))) /\
                 fe e <= I0 + e * C)
        ==> lib_ereal_le P (lib_ereal_add a (lib_ereal I0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC (SPEC `a:lib_ereal` LIB_EREAL_CASES) THEN
  ASM_REWRITE_TAC[lib_ereal_add; LIB_EREAL_LE] THEN
  REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC (SPEC `P:lib_ereal` LIB_EREAL_CASES) THEN
  ASM_REWRITE_TAC[LIB_EREAL_LE; LIB_EREAL_DISTINCT_ALL] THEN
  TRY(FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL; lib_ereal_add; LIB_EREAL_LE;
                      LIB_EREAL_DISTINCT_ALL] THEN NO_TAC) THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_TAP_REAL_LIMIT THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `d:real`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[lib_ereal_add; LIB_EREAL_LE] THEN REAL_ARITH_TAC);;

let RH_BOSE_INSERTION_TAP_SUBSET_CODE = prove
 (`!(Ys:idx->bool) P.
        FINITE Ys
        ==> ?(Is:idx->bool) s.
              FINITE Is /\ (!i. i IN Is ==> s i SUBSET Ys /\ P (s i)) /\
              (!S. S SUBSET Ys /\ P S ==> ?i. i IN Is /\ s i = S)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\S:idx->bool. Ixl (list_of_set S)) {S | S SUBSET Ys /\ P S}` THEN
  EXISTS_TAC `\i:idx. set_of_list (ixlist i)` THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; EXISTS_IN_IMAGE; ixlist] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_POWERSET];
    ASM_SMT_TAC[FINITE_SUBSET; SET_OF_LIST_OF_SET];
    ASM_SMT_TAC[SET_OF_LIST_OF_SET; FINITE_SUBSET]]);;

let RH_BOSE_INSERTION_SETUP_TAPS = prove
 (`!(r:A ring) (k:B ring) pr t TT w Js b z g.
        rh_bose_insertion_setup r k pr t /\
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        FINITE Js /\ ~(Js = {}) /\
        z IN ring_carrier (rh_bose_signals r TT) /\
        rh_bose_read r TT z g /\
        rh_pl_fun (rh_bose_insertion_env Js b) (vec 0) < rh_pl_fun g (vec 0)
        ==> lib_ereal_le
              (rh_bose_press k (rh_bose_add_taps TT Js b (\j. z)) pr t w)
              (lib_ereal_add (rh_bose_press k TT pr t w)
                 (lib_ereal
                    (rh_bose_integral t
                       (\p. max (rh_pl_fun (rh_bose_insertion_env Js b) p -
                                 rh_pl_fun g p) (&0)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_BOSE_INSERTION_TAP_POOL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ys:idx->bool` (X_CHOOSE_THEN `x:idx->idx->(idx->num)->A`
    (X_CHOOSE_THEN `rw:idx->real^(2,1)finite_sum` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`Ys:idx->bool`;
    `\S. ~(S = {}) /\
         ring_sum (rh_bose_signals (r:A ring) TT) S (x:idx->idx->(idx->num)->A) = z`]
    RH_BOSE_INSERTION_TAP_SUBSET_CODE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Is:idx->bool` (X_CHOOSE_THEN `s:idx->idx->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`t:real`; `rh_bose_insertion_env (Js:idx->bool) b`; `g:pl`]
    RH_BOSE_INSERTION_TAP_EXCESS_APPROX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC RH_BOSE_INSERTION_TAP_EREAL_LIMIT THEN
  MAP_EVERY EXISTS_TAC
   [`C:real`; `d:real`;
    `\e. rh_bose_integral t
           (\p. max (rh_pl_fun (rh_bose_insertion_env (Js:idx->bool) b) p -
                     (rh_pl_fun g p - e)) (&0))`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`Ys:idx->bool`; `rw:idx->real^(2,1)finite_sum`; `e:real`]
    RH_PAIR_EXISTS_B_INJECTIVE_APPROX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rw':idx->real^(2,1)finite_sum` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `pr:pricing`; `t:real`;
    `TT:(A)rh_bose`; `w:idx->(idx->num)->B`; `Js:idx->bool`;
    `b:idx->real^(2,1)finite_sum`; `z:idx->(idx->num)->A`;
    `rh_pl_sub g (rh_pl_const e)`; `Ys:idx->bool`; `x:idx->idx->(idx->num)->A`;
    `rw':idx->real^(2,1)finite_sum`; `Is:idx->bool`; `s:idx->idx->bool`]
    RH_BOSE_INSERTION_SETUP_PATH_BOUND) THEN
  REWRITE_TAC[RH_PL_SUB_APPLY; RH_PL_CONST_APPLY] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_TAPS_SIGNAL];
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[RH_BOSE_TAPS_TAPPED; rh_bose_tapped; rh_pl_le; RH_PAIR_PL_APPLY];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;
