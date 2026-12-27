(* ========================================================================= *)
(* Propagating a read to a tap, the propagation step of Frobenius read       *)
(* extraction (of the ERH paper). For a genuine prime field signal z with a  *)
(* read f satisfying the Frobenius coverage condition at v with intercept    *)
(* A, an exact copy of z at v costs in Bose pressure at most A q / t         *)
(* (RH_BOSE_PRESS_FROB): the copy costs at most the tap at v with intercept  *)
(* -A (RH_BOSE_PRESS_COPY_LE_TAP), the dilates of f by q^i are reads of the  *)
(* same signal (Frobenius, RH_BOSE_READ_FROB), and the uncovered deficit of  *)
(* the tap tends to 0 by dominated convergence (the tap bound of the mask    *)
(* law, integrable tap).                                                     *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_mask_law.ml,                                     *)
(* RH/rh_reflection_frob_read_extraction.ml,                                 *)
(* RH/rh_reflection_frob_read_cover.ml).                                     *)
(* - The mask law is not a hypothesis: its tap bound is the third conjunct   *)
(*   of the theorem RH_MASK_LAW (RH/rh_pressure_mask_proof.ml), cited at     *)
(*   the coefficient field integer_mod_ring q (type int) and the pricing     *)
(*   field, a ring kk:B ring with field kk; q is prime (prime q).            *)
(* - The system is TT:(int)rh_bose with rh_bose and FINITE label and row     *)
(*   sets; the pricing is pr with rh_pricing; the weight w is an element of  *)
(*   rh_bose_weights kk TT; z is z:idx->int with values in the carrier of    *)
(*   integer_mod_ring q on the labels; f is f:pl, and that f is a read of    *)
(*   the constant signal of z is rh_bose_read (integer_mod_ring q) TT        *)
(*   (rh_signal_c (integer_mod_ring q) (labels) z) f; the coverage           *)
(*   condition is rh_frob_cover q (rh_pl_fun f) v Am (the intercept A is     *)
(*   Am).                                                                    *)
(* - The system with the copy and the pressure are                           *)
(*   rh_bose_set_label TT (rh_view_sup (rh_bose_label TT) (rh_view_copy      *)
(*   (labels) v z)) and rh_bose_press kk TT pr t w. Pressures are extended   *)
(*   reals (Tensor/lib_ereal.ml); the sum with the real A q / t is           *)
(*   lib_ereal_add with lib_ereal of Am times &q over t.                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_frob_read_cover.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_bose_tap_pl.ml";;
needs "RH/rh_pressure_measure_hinge.ml";;
needs "RH/rh_reflection_frob_read_extraction.ml";;
needs "RH/rh_pressure_mask_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas.                                                          *)
(* - RH_BOSE_PRESS_FROB_ZPOW, _SIGNAL_POW: q^i-th powers fix residues and    *)
(*   constant signals over integer_mod_ring q (q prime).                     *)
(* - rh_bose_press_frob_gseq, _GSEQ, _GSEQ_READ: the running sup of 0 and    *)
(*   the dilates rh_pl_rescale f (inv(q^i)), i <= n, a read of the signal.   *)
(* - RH_BOSE_PRESS_FROB_DEFICIT: the tap deficits tend to 0 (dominated       *)
(*   convergence).                                                           *)
(* - RH_BOSE_PRESS_FROB_OF_DEFICITS: extended-real comparison from deficits  *)
(*   tending to 0.                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_PRESS_FROB_ZPOW = prove
 (`!q x i. prime q /\ x IN ring_carrier (integer_mod_ring q)
           ==> ring_pow (integer_mod_ring q) x (q EXP i) = x`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN ASM_SMT_TAC[EXP; PRIME_GE_2;
    RING_POW_POW; FINITE_INTEGRAL_DOMAIN_POW_CARD; INTEGRAL_DOMAIN_INTEGER_MOD_RING;
    FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING]);;

let RH_BOSE_PRESS_FROB_SIGNAL_POW = prove
 (`!q (Ls:idx->bool) (Xs:idx->bool) (z:idx->int) i.
        prime q /\ (!l. l IN Ls ==> z l IN ring_carrier (integer_mod_ring q))
        ==> ring_pow (rh_signal_ring (integer_mod_ring q) Ls Xs)
              (rh_signal_c (integer_mod_ring q) Ls z) (q EXP i) =
            rh_signal_c (integer_mod_ring q) Ls z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(rh_signal_c (integer_mod_ring q) (Ls:idx->bool) (z:idx->int)
                 :idx->(idx->num)->int) =
                rh_signal_c (integer_mod_ring q) Ls (RESTRICTION Ls z)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[rh_signal_c; RESTRICTION_EXTENSION; RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `Ls:idx->bool`; `Xs:idx->bool`]
    RH_SIGNAL_C) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (rand o rand) th o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
      RESTRICTION];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[RING_POW_PRODUCT_RING; RESTRICTION_EXTENSION;
    RESTRICTION; RH_BOSE_PRESS_FROB_ZPOW]);;

let rh_bose_press_frob_gseq = define
 `(rh_bose_press_frob_gseq (f:pl) (q:num) 0 =
     rh_pl_sup (rh_pair_pl (vec 0)) (rh_pl_rescale f (inv(&q pow 0)))) /\
  (rh_bose_press_frob_gseq f q (SUC n) =
     rh_pl_sup (rh_bose_press_frob_gseq f q n)
               (rh_pl_rescale f (inv(&q pow (SUC n)))))`;;

let RH_BOSE_PRESS_FROB_GSEQ = prove
 (`!(f:pl) q.
        (!n P. &0 <= rh_pl_fun (rh_bose_press_frob_gseq f q n) P) /\
        (!n i P. i <= n
                 ==> rh_pl_fun (rh_pl_rescale f (inv(&q pow i))) P <=
                     rh_pl_fun (rh_bose_press_frob_gseq f q n) P)`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [INDUCT_TAC THEN
    ASM_SMT_TAC[rh_bose_press_frob_gseq; RH_PL_SUP_APPLY; RH_PAIR_PL_APPLY;
      RH_PAIR_ZERO_APPLY];
    INDUCT_TAC THEN ASM_SMT_TAC[rh_bose_press_frob_gseq; RH_PL_SUP_APPLY]]);;

let RH_BOSE_PRESS_FROB_GSEQ_READ = prove
 (`!q (TT:(int)rh_bose) (z:idx->int) (f:pl).
        prime q /\ rh_bose (integer_mod_ring q) TT /\
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier (integer_mod_ring q)) /\
        rh_bose_read (integer_mod_ring q) TT
          (rh_signal_c (integer_mod_ring q) (rh_bose_l TT) z) f
        ==> !n. rh_bose_read (integer_mod_ring q) TT
                  (rh_signal_c (integer_mod_ring q) (rh_bose_l TT) z)
                  (rh_bose_press_frob_gseq f q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. rh_bose_read (integer_mod_ring q) (TT:(int)rh_bose)
          (rh_signal_c (integer_mod_ring q) (rh_bose_l TT) (z:idx->int))
          (rh_pl_rescale (f:pl) (inv(&q pow j)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_READ_FROB; INTEGER_MOD_RING_CHAR; rh_bose_signals;
     RH_BOSE_PRESS_FROB_SIGNAL_POW];
    ALL_TAC] THEN
  INDUCT_TAC THEN ASM_SMT_TAC[rh_bose_press_frob_gseq; RH_BOSE_READ_RULES;
    RH_BOSE_TAPS_CENTER]);;

let RH_BOSE_PRESS_FROB_DEFICIT = prove
 (`!t q (f:real^2->real) (v:real^2) Am (gs:num->pl).
        &0 < t /\ 1 <= q /\ &0 < Am /\ rh_frob_cover q f v Am /\
        (!n P. &0 <= rh_pl_fun (gs n) P) /\
        (!n i P. i <= n
                 ==> &q pow i * f (inv(&q pow i) % P) <= rh_pl_fun (gs n) P)
        ==> ((\n. rh_bose_integral t
                    (\P. max (rh_pair_eval (rh_pair_mk v (--Am)) P -
                              rh_pl_fun (gs n) P) (&0)))
             ---> &0) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RH_PAIR_MK_APPLY] THEN
  SUBGOAL_THEN
   `!n. rh_bose_integrable t
          (\P. max (((v:real^2) dot P + --Am) - rh_pl_fun ((gs:num->pl) n) P) (&0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `(\P. max (((v:real^2) dot P + --Am) - rh_pl_fun ((gs:num->pl) n) P) (&0)) =
      rh_pl_fun (rh_pl_sup (rh_pl_sub (rh_pair_pl (rh_pair_mk v (--Am)))
                                      (gs n)) rh_pl_zero)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_PL_SUP_APPLY; RH_PL_SUB_APPLY; RH_PAIR_PL_APPLY;
       RH_PL_ZERO_APPLY; RH_PAIR_MK_APPLY];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_PL_INTEGRABLE_BOSE THEN
    REWRITE_TAC[RH_PL_SUP_APPLY; RH_PL_SUB_APPLY; RH_PAIR_PL_APPLY;
                RH_PL_ZERO_APPLY; RH_PAIR_MK_APPLY] THEN
    EXISTS_TAC `Am / (norm(v:real^2) + &1)` THEN
    ASM_SMT_TAC[NORM_POS_LE; NORM_CAUCHY_SCHWARZ_ABS; REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t:real`; `rh_pair_mk (v:real^2) (--Am)`]
    RH_INTEGRABLE_PAIR_BOSE) THEN
  REWRITE_TAC[RH_PAIR_MK_PROJ; RH_PAIR_MK_APPLY] THEN
  ANTS_TAC THENL [UNDISCH_TAC `&0 < Am` THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_bose_integrable]) THEN
  ASM_SIMP_TAC[rh_bose_integral; rh_bose_integrable; TENDSTO_REAL; o_DEF; LIFT_DROP;
    LIFT_NUM] THEN
  MP_TAC(ISPECL
   [`\n (p:real^2). lift(rh_bose_measure_density t p *
                        max (((v:real^2) dot p + --Am) - rh_pl_fun ((gs:num->pl) n) p)
                            (&0))`;
    `\p:real^2. vec 0:real^1`;
    `\p:real^2. lift(rh_bose_measure_density t p * max ((v:real^2) dot p + --Am) (&0))`;
    `(:real^2)`] DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[INTEGRAL_0] THEN
  MATCH_MP_TAC(TAUT `a /\ (b /\ c ==> d) ==> (a ==> b /\ c) ==> d`) THEN
  CONJ_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  REWRITE_TAC[IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`n:num`; `x:real^2`] THEN
    REWRITE_TAC[NORM_LIFT; LIFT_DROP] THEN
    MP_TAC(SPECL [`t:real`; `x:real^2`] RH_BOSE_PROJ_DENSITY_NONNEG) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real^2`]) THEN
    SPEC_TAC(`rh_bose_measure_density t x`,`d:real`) THEN
    SPEC_TAC(`rh_pl_fun ((gs:num->pl) n) x`,`g:real`) THEN
    ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL];
    X_GEN_TAC `x:real^2` THEN MATCH_MP_TAC LIM_EVENTUALLY THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    ASM_CASES_TAC `(v:real^2) dot x <= Am` THENL
     [EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
      MATCH_MP_TAC(MESON[REAL_MUL_RZERO] `!d y:real. y = &0 ==> d * y = &0`) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `rh_frob_cover q f (v:real^2) Am` THEN
    REWRITE_TAC[rh_frob_cover] THEN
    DISCH_THEN(MP_TAC o SPEC `x:real^2`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `~((v:real^2) dot x <= Am)` THEN REAL_ARITH_TAC;
                    ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN EXISTS_TAC `i:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
    MATCH_MP_TAC(MESON[REAL_MUL_RZERO] `!d y:real. y = &0 ==> d * y = &0`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `i:num`; `x:real^2`]) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DOT_RMUL]) THEN
    SUBGOAL_THEN `&0 < &q pow i` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `(v:real^2) dot x <= &q pow i * f (inv (&q pow i) % x:real^2)`
    MP_TAC THENL
     [MP_TAC(SPECL [`&q pow i`; `inv(&q pow i) * ((v:real^2) dot x)`;
                    `f (inv (&q pow i) % x:real^2):real`] REAL_LE_LMUL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_MUL_ASSOC; REAL_MUL_RINV;
                   REAL_LT_IMP_NZ; REAL_MUL_LID]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < Am` THEN REAL_ARITH_TAC]);;

let RH_BOSE_PRESS_FROB_OF_DEFICITS = prove
 (`!X Y (d:num->real).
        (!n. lib_ereal_le X (lib_ereal_add Y (lib_ereal (d n)))) /\
        (d ---> &0) sequentially
        ==> lib_ereal_le X Y`,
  REWRITE_TAC[LIB_EREAL_FORALL_THM; lib_ereal_le; lib_ereal_add;
              LIB_EREAL_DISTINCT_ALL] THEN
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `&0 <= y - x <=> x - y <= &0`] THEN
  ASM_SMT_TAC[REALLIM_LBOUND; TRIVIAL_LIMIT_SEQUENTIALLY; ALWAYS_EVENTUALLY]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_PRESS_FROB = prove
 (`!q (kk:B ring) (TT:(int)rh_bose)
    (pr:(B->real)#(plane_price_b#(int->B)))
    (t:real) (w:idx->(idx->num)->B) (z:idx->int) (f:pl) (Am:real)
    (v:real^2).
        prime q /\ field kk /\
        rh_bose (integer_mod_ring q) TT /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT) /\
        rh_pricing (integer_mod_ring q) kk pr /\ &0 < t /\
        w IN ring_carrier (rh_bose_weights kk TT) /\
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier (integer_mod_ring q)) /\
        rh_bose_read (integer_mod_ring q) TT
          (rh_signal_c (integer_mod_ring q) (rh_bose_l TT) z) f /\
        &0 < Am /\ rh_frob_cover q (rh_pl_fun f) v Am
        ==> lib_ereal_le
              (rh_bose_press kk
                 (rh_bose_set_label TT
                    (rh_view_sup (rh_bose_label TT)
                       (rh_view_copy (rh_bose_l TT) v z)))
                 pr t w)
              (lib_ereal_add (rh_bose_press kk TT pr t w)
                 (lib_ereal ((Am * &q) / t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(SPEC_ALL(ISPEC `integer_mod_ring q` RH_BOSE_PRESS_COPY_LE_TAP)) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; REAL_LT_IMP_LE;
               ARITH_RULE `2 <= q ==> ~(q = 0)`; CARD_INTEGER_MOD_RING] THEN
  MATCH_MP_TAC(MESON[LIB_EREAL_LE_ADD2; LIB_EREAL_LE_REFL; LIB_EREAL_LE_TRANS]
   `!X Z Y c. lib_ereal_le Z Y
              ==> lib_ereal_le X (lib_ereal_add Z c)
                  ==> lib_ereal_le X (lib_ereal_add Y c)`) THEN
  MATCH_MP_TAC RH_BOSE_PRESS_FROB_OF_DEFICITS THEN
  EXISTS_TAC
   `\n. rh_bose_integral t
          (\P. max (rh_pair_eval (rh_pair_mk (v:real^2) (--Am)) P -
                    rh_pl_fun (rh_bose_press_frob_gseq f q n) P) (&0))` THEN
  MP_TAC(SPEC_ALL RH_BOSE_PRESS_FROB_GSEQ) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`integer_mod_ring q`; `kk:B ring`; `pr:(B->real)#(plane_price_b#(int->B))`;
      `t:real`; `TT:(int)rh_bose`; `w:idx->(idx->num)->B`;
      `rh_pair_mk (v:real^2) (--Am)`;
      `(rh_signal_c (integer_mod_ring q) (rh_bose_l (TT:(int)rh_bose))
          (z:idx->int):idx->(idx->num)->int)`;
      `rh_bose_press_frob_gseq f q n`]
     (CONJUNCT2(CONJUNCT2 RH_MASK_LAW))) THEN
    ASM_SMT_TAC[RH_PAIR_MK_PROJ; RH_BOSE_READ_SIGNAL; RH_BOSE_PRESS_FROB_GSEQ_READ];
    MP_TAC(ISPECL [`t:real`; `q:num`; `rh_pl_fun f`; `v:real^2`; `Am:real`;
                   `rh_bose_press_frob_gseq f q`] RH_BOSE_PRESS_FROB_DEFICIT) THEN
    ASM_SMT_TAC[RH_PL_RESCALE_APPLY; real_div; REAL_INV_INV]]);;
