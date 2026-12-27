(* ========================================================================= *)
(* Frobenius and the boost. The exponent k of the power computation is a     *)
(* power of q, so before passing to the quotient the k-th power of a         *)
(* representative plus that of the remainder recovers the genuine signal;    *)
(* depth of the difference between the pulse output and the scrambled input  *)
(* is checked on the contact set of each tangent and the finite maximum      *)
(* over a tangent cover gives the boosted depth (the boost of the ERH        *)
(* paper): RH_RESONANCE_TANGENT_CONTEXT_BOOST.                               *)
(*                                                                           *)
(* Encoding: as in RH/rh_resonance_tangent_power.ml. That q is a prime is    *)
(* the hypothesis prime q; the conclusion of                                 *)
(* RH_RESONANCE_TANGENT_CONTEXT_BOOST is has applied to iota of the          *)
(* restriction to the labels of the lane difference                          *)
(* \e. ring_sub (integer_mod_ring q) (out j e) (rh_resonance_setup_b s j e)  *)
(* and rh_resonance_params_boost_dep q p, for lanes j < n (the form of the   *)
(* statement of RH_RESONANCE_DEPTH_TRANSFER,                                 *)
(* RH/rh_resonance_tangent_transfer.ml). The other theorems                  *)
(* (RH_RESONANCE_TANGENT_BOOST_..., among them _BOOST_DEEP_POW_K,            *)
(* _BOOST_POW_FIX and _BOOST_LOCAL) are internal.                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_power.ml";;
needs "RH/rh_resonance_geometry_support.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
needs "Library/fieldtheory.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_TANGENT_BOOST_K_POW = prove
 (`!q p. rh_resonance_params q p ==> ?j. rh_resonance_params_k p = q EXP j`,
  REWRITE_TAC[rh_resonance_params] THEN MESON_TAC[]);;

let RH_RESONANCE_TANGENT_BOOST_VEC_POW_LANE = prove
 (`!(r:A ring) n x m a.
        a < n
        ==> ring_pow (rh_resonance_tangent_vec r n) x m a = ring_pow r (x a) m`,
  ASM_SIMP_TAC[rh_resonance_tangent_vec; RING_POW_PRODUCT_RING; RESTRICTION; IN_ELIM_THM]);;

let RH_RESONANCE_TANGENT_BOOST_VEC_EQ = prove
 (`!(r:A ring) n x y.
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        (!a. a < n ==> x a = y a)
        ==> x = y`,
  REWRITE_TAC[rh_resonance_tangent_vec; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
              EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM] THEN
  MESON_TAC[]);;

let RH_RESONANCE_TANGENT_BOOST_DEEP_POW_K = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x f.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_vec r n) /\
        rh_resonance_tangent_deep p has n x f
        ==> rh_resonance_tangent_deep p has n
              (ring_pow (rh_resonance_tangent_vec r n) x
                 (rh_resonance_params_k p))
              (\P. &(rh_resonance_params_k p) *
                   f (inv(&(rh_resonance_params_k p)) % P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `j:num` o MATCH_MP RH_RESONANCE_TANGENT_BOOST_K_POW) THEN
  UNDISCH_TAC `rh_resonance_tangent_deep p (has:A->(real^2->real)->bool) n x f` THEN
  REWRITE_TAC[rh_resonance_tangent_deep] THEN DISCH_TAC THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_BOOST_VEC_POW_LANE] THEN
  SUBGOAL_THEN `(x:num->A) a IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_VEC_LANE]; ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_PROBES_DEPTH_HAS_MONO THEN
  ASM_SMT_TAC[RING_POW; REAL_OF_NUM_POW; RH_PROBES_DEPTH_HAS_POW]);;

let RH_RESONANCE_TANGENT_BOOST_SIG_FERMAT = prove
 (`!q (Es:E->bool) n x j.
        prime q /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)
        ==> ring_pow (rh_resonance_tangent_sig_ring q Es n) x (q EXP j) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_resonance_tangent_sig_ring; rh_probes_signal_ring;
              RING_POW_PRODUCT_RING; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
              EXTENSIONAL; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  X_GEN_TAC `a:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `e:E` THEN REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[EXP; RING_POW_1] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
  ASM_SMT_TAC[FINITE_INTEGRAL_DOMAIN_POW_CARD; INTEGRAL_DOMAIN_INTEGER_MOD_RING;
    FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ]);;

let RH_RESONANCE_TANGENT_BOOST_POW_FIX = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n x.
        prime q /\ rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)
        ==> ring_pow (rh_resonance_tangent_vec r n)
              (rh_resonance_tangent_lift iota n x) (rh_resonance_params_k p) =
            rh_resonance_tangent_lift iota n x`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_BOOST_K_POW; RH_RESONANCE_TANGENT_LIFT_HOM;
    RING_HOMOMORPHISM_POW; RH_RESONANCE_TANGENT_BOOST_SIG_FERMAT]);;

let RH_RESONANCE_TANGENT_BOOST_VEC_FROB = prove
 (`!q (Es:E->bool) (r:A ring) iota has p n y z.
        prime q /\ rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        y IN ring_carrier (rh_resonance_tangent_vec r n) /\
        z IN ring_carrier (rh_resonance_tangent_vec r n)
        ==> ring_pow (rh_resonance_tangent_vec r n)
              (ring_sub (rh_resonance_tangent_vec r n) y z)
              (rh_resonance_params_k p) =
            ring_sub (rh_resonance_tangent_vec r n)
              (ring_pow (rh_resonance_tangent_vec r n) y (rh_resonance_params_k p))
              (ring_pow (rh_resonance_tangent_vec r n) z (rh_resonance_params_k p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `j:num` o MATCH_MP RH_RESONANCE_TANGENT_BOOST_K_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:num`] RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
  ASM_SIMP_TAC[ring_endomorphism; RH_PROBES_DEPTH_CHAR] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_TANGENT_BOOST_VEC_EQ THEN
  ASM_SMT_TAC[RING_POW; RING_SUB; RH_RESONANCE_TANGENT_BOOST_VEC_POW_LANE;
    RH_RESONANCE_TANGENT_VEC_LANE]);;

let RH_RESONANCE_TANGENT_BOOST_REM_POW = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l n x.
        prime q /\ rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n)
        ==> ring_pow (rh_resonance_tangent_vec r n)
              (rh_resonance_tangent_rem q r iota has p l 1 n x)
              (rh_resonance_params_k p) =
            ring_sub (rh_resonance_tangent_vec r n)
              (rh_resonance_tangent_lift iota n x)
              (ring_pow (rh_resonance_tangent_vec r n)
                 (rh_resonance_tangent_rep q r iota has p l 1 n x)
                 (rh_resonance_params_k p))`,
  ASM_SIMP_TAC[rh_resonance_tangent_rem; RH_RESONANCE_TANGENT_SPLIT_LIFT_IN;
    RH_RESONANCE_TANGENT_BOOST_VEC_FROB; RH_RESONANCE_TANGENT_REP_IN;
    RH_RESONANCE_TANGENT_BOOST_POW_FIX]);;

let RH_RESONANCE_TANGENT_BOOST_HIGH_UNIT = prove
 (`!q (Es:E->bool) (r:A ring) iota has p l n x.
        rh_probes_depth q Es r iota has /\ rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        x IN ring_carrier (rh_resonance_tangent_sig_ring q Es n) /\
        rh_resonance_tangent_ready q p iota has n 1 x
        ==> rh_resonance_tangent_high p has n
              (ring_pow (rh_resonance_tangent_vec r n)
                 (rh_resonance_tangent_rem q r iota has p l 1 n x)
                 (rh_resonance_params_k p))
              (rh_resonance_tangent_contact q p l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
                 `has:A->(real^2->real)->bool`; `p:num#real`; `l:real#real#real`;
                 `1`; `n:num`; `x:num->E->int`] RH_RESONANCE_TANGENT_READY_REM_HIGH) THEN
  ASM_SIMP_TAC[rh_resonance_tangent_high] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `Es:E->bool`; `r:A ring`; `iota:(E->int)->A`;
                 `has:A->(real^2->real)->bool`; `p:num#real`; `n:num`;
                 `rh_resonance_tangent_rem q (r:A ring) (iota:(E->int)->A)
                    (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n x`;
                 `rh_resonance_tangent_cap p (rh_resonance_tangent_strip p l 1)`]
         RH_RESONANCE_TANGENT_BOOST_DEEP_POW_K) THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_REP_IN] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM rh_resonance_tangent_high] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_HIGH THEN
  EXISTS_TAC `\P:real^2. &(rh_resonance_params_k p) *
                         rh_resonance_tangent_cap p (rh_resonance_tangent_strip p l 1)
                           (inv(&(rh_resonance_params_k p)) % P)` THEN
  ASM_SIMP_TAC[RING_POW; RH_RESONANCE_TANGENT_REP_IN] THEN X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_CAP_ON; RH_RESONANCE_TANGENT_CONTACT_STRIP_UNIT] THEN
  ASM_SMT_TAC[REAL_MUL_LID; REAL_LE_RMUL; REAL_OF_NUM_LE; RH_RESONANCE_PARAMS_K_POS; REAL_POW_LE;
    RH_RESONANCE_PARAMS_B_POS]);;

let RH_RESONANCE_TANGENT_BOOST_HIGH_LOWER = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l a.
        rh_resonance_params q p /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        (!b e. b < n /\ e IN rh_view_carrier V
               ==> a b e IN ring_carrier (integer_mod_ring q)) /\
        rh_resonance_held V (rh_resonance_params_kdown p) n a
        ==> rh_resonance_tangent_high p has n
              (rh_resonance_tangent_lift iota n
                 (rh_resonance_tangent_restrict (rh_view_carrier V) n a))
              (rh_resonance_tangent_contact q p l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `p:num#real`; `V:(real^2)view`; `n:num`;
                 `s:(int)rh_resonance_setup`; `iota:(idx->int)->A`;
                 `has:A->(real^2->real)->bool`; `rh_resonance_params_kdown p`;
                 `a:num->idx->int`] RH_RESONANCE_TANGENT_POWER_CONTEXT_CELL) THEN
  ASM_REWRITE_TAC[RH_RESONANCE_PARAMS_CELLS] THEN DISCH_TAC THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_HIGH THEN
  EXISTS_TAC `rh_pl_fun (rh_cell_support (rh_resonance_params_kdown p))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_POWER_LIFT_IN];
    ALL_TAC] THEN
  X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= rh_resonance_slope P` ASSUME_TAC THENL
   [UNDISCH_TAC `P IN rh_resonance_tangent_contact q p l` THEN
    ASM_SIMP_TAC[rh_resonance_tangent_contact; rh_resonance_params_boost_region; IN_ELIM_THM;
      IN_REAL_INTERVAL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PARAMS_KDOWN_LOWER) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_G_POS; RH_RESONANCE_TANGENT_ZONE_ONE;
      RH_RESONANCE_TANGENT_CONTACT_ZONE; RH_RESONANCE_PARAMS_K_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= z ==> x <= z`) THEN
  RH_RESONANCE_PULSE_BOUND_TAC `q:num` `p:num#real` THEN
  TRANS_TAC REAL_LE_TRANS `rh_resonance_params_b p pow 10 * &1` THEN ASM_SMT_TAC[REAL_MUL_RID;
    REAL_POW_MONO; REAL_LE_LMUL; REAL_POW_LE; RH_RESONANCE_TANGENT_ZONE_ONE;
    RH_RESONANCE_TANGENT_CONTACT_ZONE]);;

let RH_RESONANCE_TANGENT_BOOST_RESTRICT_ADD = prove
 (`!q (Es:E->bool) n (x:num->E->int) y.
        rh_resonance_tangent_restrict Es n
          (\a e. ring_add (integer_mod_ring q) (x a e) (y a e)) =
        ring_add (rh_resonance_tangent_sig_ring q Es n)
          (rh_resonance_tangent_restrict Es n x)
          (rh_resonance_tangent_restrict Es n y)`,
  ASM_SIMP_TAC[rh_resonance_tangent_restrict; rh_resonance_tangent_sig_ring; rh_probes_signal_ring;
    PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_RESONANCE_TANGENT_BOOST_GAP_ADD = prove
 (`!q p (V:(real^2)view) n x u a.
        rh_resonance_gap (integer_mod_ring q) p V n x u a
        ==> rh_resonance_tangent_restrict (rh_view_carrier V) n x =
            ring_add (rh_resonance_tangent_sig_ring q (rh_view_carrier V) n)
              (rh_resonance_tangent_restrict (rh_view_carrier V) n u)
              (rh_resonance_tangent_restrict (rh_view_carrier V) n a)`,
  ASM_SMT_TAC[rh_resonance_gap; RH_RESONANCE_TANGENT_BOOST_RESTRICT_ADD;
              RH_RESONANCE_TANGENT_POWER_RESTRICT_CONGR]);;

let RH_RESONANCE_TANGENT_BOOST_LOCAL = prove
 (`!q p (V:(real^2)view) n s (r:A ring) iota has l (out:num->idx->int).
        prime q /\ rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_pulse (integer_mod_ring q) p V n s out
        ==> rh_resonance_tangent_deep p has n (rh_resonance_tangent_lift (iota:(idx->int)->A) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (\a e. ring_sub (integer_mod_ring q) (out a e) (rh_resonance_setup_b (s:(int)rh_resonance_setup) a e)))) (\P:real^2. if P IN rh_resonance_tangent_contact q p l then rh_resonance_tangent_goal q p P else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_CONTEXT_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `u:num->idx->int` (X_CHOOSE_THEN `a:num->idx->int`
       STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_TANGENT_POWER_GAP_TYPED) THEN
  SUBGOAL_THEN `(rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n
    (out:num->idx->int)) IN ring_carrier
                  (rh_resonance_tangent_sig_ring q (rh_view_carrier (V:(real^2)view)) n)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_RESONANCE_TANGENT_POWER_RESTRICT_IN; RH_RESONANCE_DERIVED_TYPED;
      RH_RESONANCE_PULSE_DERIVED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
                 `iota:(idx->int)->A`; `has:A->(real^2->real)->bool`;
                 `p:num#real`; `l:real#real#real`; `rh_resonance_params_k p`; `n:num`;
                 `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (out:num->idx->int)`] RH_RESONANCE_TANGENT_REP_IN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
                 `iota:(idx->int)->A`; `has:A->(real^2->real)->bool`;
                 `p:num#real`; `l:real#real#real`; `1`; `n:num`;
                 `rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int)`] RH_RESONANCE_TANGENT_REP_IN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
                 `iota:(idx->int)->A`; `has:A->(real^2->real)->bool`; `n:num`]
         RH_RESONANCE_TANGENT_LIFT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier (rh_resonance_tangent_sig_ring q
                             (rh_view_carrier (V:(real^2)view)) n)
        ==> rh_resonance_tangent_lift (iota:(idx->int)->A) n w IN
            ring_carrier (rh_resonance_tangent_vec (r:A ring) n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(rh_resonance_tangent_lift (iota:(idx->int)->A) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (\a e. ring_sub (integer_mod_ring q) (out a e) (rh_resonance_setup_b (s:(int)rh_resonance_setup) a e)))) = (ring_add (rh_resonance_tangent_vec (r:A ring) n) (ring_sub (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (rh_resonance_params_k p) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (out:num->idx->int))) (ring_pow (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int))) (rh_resonance_params_k p))) (ring_sub (rh_resonance_tangent_vec (r:A ring) n) (ring_sub (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rem q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (rh_resonance_params_k p) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (out:num->idx->int))) (ring_pow (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rem q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int))) (rh_resonance_params_k p))) (rh_resonance_tangent_lift (iota:(idx->int)->A) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (a:num->idx->int)))))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_TANGENT_POWER_RESTRICT_SUB; ETA_AX;
      RH_RESONANCE_TANGENT_BOOST_GAP_ADD] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_ADD; MATCH_MP RING_HOMOMORPHISM_SUB th;
                                       MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    ASM_SIMP_TAC[RH_RESONANCE_TANGENT_BOOST_REM_POW; rh_resonance_tangent_rem] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (r:(num->A) ring) lo (ring_add r lu la) =
      ring_add r (ring_sub r ro pk)
        (ring_sub r (ring_sub r (ring_sub r lo ro) (ring_sub r lu pk)) la)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_ADD THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW] THEN CONJ_TAC THENL
   [UNDISCH_TAC `rh_resonance_tangent_cong (r:A ring) p (l:real#real#real) (has:A->(real^2->real)->bool) (rh_resonance_params_k p) n (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (rh_resonance_params_k p) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (out:num->idx->int))) (ring_pow (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rep q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int))) (rh_resonance_params_k p))` THEN
    REWRITE_TAC[rh_resonance_tangent_cong; rh_resonance_tangent_tight] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_MONO THEN
    EXISTS_TAC `\P:real^2. max (rh_resonance_tangent_ask p l
                                  (rh_resonance_params_k p) {} P) (&0)` THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW] THEN CONJ_TAC THENL
     [RH_RESONANCE_TANGENT_ASM_TAC RH_RESONANCE_TANGENT_DEEP_SUP THEN
      ASM_SIMP_TAC[RING_SUB; RING_POW; ETA_AX] THEN
      ASM_SMT_TAC[RH_RESONANCE_TANGENT_DEEP_BOT; RING_SUB; RING_POW];
      ASM_SMT_TAC[RH_RESONANCE_TANGENT_ASK_OFF; RH_RESONANCE_TANGENT_GOAL_BOUND]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_resonance_tangent_high p (has:A->(real^2->real)->bool) n (rh_resonance_tangent_rem q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) (rh_resonance_params_k p) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (out:num->idx->int)))
      (rh_resonance_tangent_contact q p (l:real#real#real)) /\
    rh_resonance_tangent_high p has n (ring_pow (rh_resonance_tangent_vec (r:A ring) n) (rh_resonance_tangent_rem q (r:A ring) (iota:(idx->int)->A) (has:A->(real^2->real)->bool) p (l:real#real#real) 1 n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (u:num->idx->int))) (rh_resonance_params_k p)) (rh_resonance_tangent_contact q p l) /\
    rh_resonance_tangent_high p has n (rh_resonance_tangent_lift (iota:(idx->int)->A) n (rh_resonance_tangent_restrict (rh_view_carrier (V:(real^2)view)) n (a:num->idx->int))) (rh_resonance_tangent_contact q p l)`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_HIGH_RESTRICT; RH_RESONANCE_TANGENT_READY_REM_HIGH;
      RH_RESONANCE_TANGENT_CONTACT_ZONE; RH_RESONANCE_TANGENT_ZONE_STRIP;
      RH_RESONANCE_TANGENT_BOOST_HIGH_UNIT; RH_RESONANCE_TANGENT_BOOST_HIGH_LOWER];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_resonance_tangent_high; RH_RESONANCE_TANGENT_DEEP_MONO; RING_SUB; RING_POW;
    RH_RESONANCE_TANGENT_DEEP_SUB; RH_RESONANCE_TANGENT_CAP_ON; RH_RESONANCE_TANGENT_GOAL_SMALL;
    RH_RESONANCE_TANGENT_CAP_NONNEG]);;

let RH_RESONANCE_TANGENT_CONTEXT_BOOST = prove
 (`!q (p:num#real) (V:(real^2)view) n s (r:A ring) iota has
    (out:num->idx->int).
        prime q /\ rh_resonance_params q p /\
        rh_resonance_setup (integer_mod_ring q) p V n s /\
        rh_probes_depth q (rh_view_carrier V) r iota has /\
        rh_resonance_tangent_context q p V n s iota has /\
        rh_resonance_pulse (integer_mod_ring q) p V n s out
        ==> !j. j < n
                ==> has (iota (RESTRICTION (rh_view_carrier V)
                                 (\e. ring_sub (integer_mod_ring q) (out j e)
                                        (rh_resonance_setup_b s j e))))
                        (rh_resonance_params_boost_dep q p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:real#real#real->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL [`q:num`; `rh_view_carrier (V:(real^2)view)`; `r:A ring`;
                       `iota:(idx->int)->A`; `has:A->(real^2->real)->bool`;
                       `S:real#real#real->bool`]
               RH_PROBES_DEPTH_COVER_FINSET) THEN
  MAP_EVERY EXISTS_TAC
   [`\(l:real#real#real) (P:real^2).
        rh_resonance_params_c p *
        (if P IN rh_resonance_tangent_contact q p l
         then rh_resonance_tangent_goal q p P else &0)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rh_resonance_derived (integer_mod_ring q) p V n s (rh_resonance_params_k p)
      (3 * rh_resonance_params_k p) (out:num->idx->int) /\
    rh_resonance_derived (integer_mod_ring q) p V n s 1 1
      (rh_resonance_setup_b (s:(int)rh_resonance_setup))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PULSE_DERIVED; RH_RESONANCE_SETUP_DERIVED_B];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                GEN_REWRITE_RULE I [rh_probes_depth]) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[rh_probes_signal_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN;
      RESTRICTION_IN_EXTENSIONAL; RESTRICTION; RING_SUB; RH_RESONANCE_DERIVED_TYPED];
    X_GEN_TAC `l:real#real#real` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_BOOST_LOCAL) THEN
    ASM_SIMP_TAC[rh_resonance_tangent_deep; rh_resonance_tangent_lift;
      rh_resonance_tangent_restrict; RESTRICTION; IN_ELIM_THM];
    ASM_SMT_TAC[rh_resonance_params_boost_dep; rh_resonance_tangent_goal]]);;
