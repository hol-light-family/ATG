(* ========================================================================= *)
(* From holdings to taps. A label signal held at a site s by the centered    *)
(* label view of a Bose system is a tap of the system at intercept zero      *)
(* (RH_BOSE_TAPS_HOLDS).                                                     *)
(*                                                                           *)
(* Encoding (RH/rh_label_holds.ml, RH/rh_pressure_bose_defs.ml).             *)
(*  - Bose systems are TT:(A)rh_bose over r:A ring, with the hypotheses      *)
(*    rh_bose r TT and FINITE (rh_bose_l TT) for the label set; the          *)
(*    centered label view is rh_view_center (rh_bose_label TT); that a view  *)
(*    V holds z at s is rh_view_holds V s z; the signal is z:idx->A, with    *)
(*    the hypothesis that its values on the labels are in the carrier of     *)
(*    r; the tapped signal is rh_signal_c r (rh_bose_l TT) z, and the site   *)
(*    s with intercept zero is the pair rh_pair_mk s (&0).                   *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_label_holds.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_HOLDS_SIGNAL_C_IN = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (f:idx->A).
        (!l. l IN Ls ==> f l IN ring_carrier r)
        ==> (rh_signal_c r Ls f:idx->(idx->num)->A) IN
            ring_carrier (rh_signal_ring r Ls Xs)`,
  MATCH_ACCEPT_TAC RH_BOSE_SIGNAL_C_IN);;

let RH_ACTIVATION_HOLDS_PAIR_SEGMENT = prove
 (`!u v (s:real^2) t.
        u % rh_pair_mk s (&0) + v % rh_pair_mk t (&0) =
        rh_pair_mk (u % s + v % t) (&0)`,
  REWRITE_TAC[rh_pair_mk; GSYM PASTECART_CMUL; PASTECART_ADD; LIFT_NUM;
              VECTOR_MUL_RZERO; VECTOR_ADD_LID]);;

let RH_ACTIVATION_HOLDS_C_CONGR = prove
 (`!(r:A ring) (Ls:idx->bool) (f:idx->A) g.
        (!l. l IN Ls ==> f l = g l)
        ==> (rh_signal_c r Ls f:idx->(idx->num)->A) = rh_signal_c r Ls g`,
  SIMP_TAC[rh_signal_c; RESTRICTION_EXTENSION]);;

let RH_ACTIVATION_HOLDS_POLY_CONST_SUM = prove
 (`!(r:A ring) (Xs:idx->bool) (A0:B->bool) (c:B->A).
        FINITE A0 /\ (!a. a IN A0 ==> c a IN ring_carrier r)
        ==> (poly_const r (ring_sum r A0 c):(idx->num)->A) =
            ring_sum (poly_ring r Xs) A0 (\a. poly_const r (c a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:B->A`; `A0:B->bool`]
    (MATCH_MP RING_HOMOMORPHISM_SUM
      (ISPECL [`r:A ring`; `Xs:idx->bool`] RING_HOMOMORPHISM_POLY_CONST))) THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM]);;

let RH_ACTIVATION_HOLDS_C_SUM = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (A0:B->bool) (d:B->idx->A)
    (h:B->idx->A).
        FINITE A0 /\
        (!a e. a IN A0 /\ e IN Ls
               ==> d a e IN ring_carrier r /\ h a e IN ring_carrier r)
        ==> (rh_signal_c r Ls
               (\e. ring_sum r A0 (\a. ring_mul r (d a e) (h a e)))
             :idx->(idx->num)->A) =
            ring_sum (rh_signal_ring r Ls Xs) A0
              (\a. ring_mul (rh_signal_ring r Ls Xs) (rh_signal_c r Ls (d a))
                            (rh_signal_c r Ls (h a)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_signal_ring] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; rh_signal_ring; RH_ACTIVATION_HOLDS_SIGNAL_C_IN];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_signal_c; RESTRICTION_EXTENSION] THEN X_GEN_TAC `l:idx` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ACTIVATION_HOLDS_POLY_CONST_SUM o
    lhand o snd) THEN
  ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; RING_HOMOMORPHISM_POLY_CONST;
    ring_homomorphism]);;

let RH_ACTIVATION_HOLDS_SUM_DELTA_MUL = prove
 (`!(r:A ring) (s:K->bool) i w.
        i IN s /\ (!k. k IN s ==> w k IN ring_carrier r)
        ==> ring_sum r s
              (\k. ring_mul r (if i = k then ring_1 r else ring_0 r) (w k)) =
            w i`,
  SMT_TAC[RING_SUM_DELTA_MUL]);;

let RH_ACTIVATION_HOLDS_BASE_TAPS = prove
 (`!(r:A ring) (TT:(A)rh_bose).
     rh_bose r TT /\ FINITE (rh_bose_l TT)
     ==> !V s c. rh_view_holds_base V s c
                 ==> V = rh_view_center (rh_bose_label TT)
                     ==> !f:idx->A.
                           (!l. l IN rh_bose_l TT ==> f l IN ring_carrier r) /\
                           (!e e'. e IN rh_view_carrier V /\
                                   e' IN rh_view_carrier V /\ c e = c e'
                                   ==> f e = f e')
                           ==> rh_bose_taps r TT (rh_signal_c r (rh_bose_l TT) f)
                                            (rh_pair_mk s (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_VIEW_HOLDS_BASE_INDUCT THEN REPEAT CONJ_TAC THENL
  [ASM_SMT_TAC[RH_BOSE_TAPS_RULES; rh_view_has; RH_VIEW_REL_IN];
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih1")
    (CONJUNCTS_THEN2 (LABEL_TAC "ih2") (LABEL_TAC "det"))) THEN
  DISCH_THEN SUBST_ALL_TAC THEN X_GEN_TAC `f:idx->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_center (rh_bose_label (TT:(A)rh_bose))) =
    rh_bose_l TT`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[RH_VIEW_REL_CENTER; rh_bose_l]; ALL_TAC] THEN
  ABBREV_TAC
   `d = \a e. if (c1:idx->idx->bool) e = a then ring_1 (r:A ring)
              else ring_0 r` THEN
  ABBREV_TAC
   `h = \a e. if ?e''. e'' IN rh_bose_l (TT:(A)rh_bose) /\
                       (c1:idx->idx->bool) e'' = a /\
                       (c2:idx->idx->bool) e'' = c2 e
              then (f:idx->A) (@e''. e'' IN rh_bose_l TT /\ c1 e'' = a /\
                                     c2 e'' = c2 e)
              else ring_0 (r:A ring)` THEN
  SUBGOAL_THEN
   `(rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (f:idx->A)
     :idx->(idx->num)->A) =
    rh_signal_c r (rh_bose_l TT)
      (\e. ring_sum r (IMAGE (c1:idx->idx->bool) (rh_bose_l TT))
             (\a. ring_mul r (d a e) (h a e)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RH_ACTIVATION_HOLDS_C_CONGR THEN X_GEN_TAC `l:idx` THEN
    DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["d"; "h"] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_ACTIVATION_HOLDS_SUM_DELTA_MUL o
      rand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `rh_bose_l (TT:(A)rh_bose)`;
                 `rh_bose_x (TT:(A)rh_bose)`;
                 `IMAGE (c1:idx->idx->bool) (rh_bose_l (TT:(A)rh_bose))`;
                 `d:(idx->bool)->idx->A`; `h:(idx->bool)->idx->A`]
     RH_ACTIVATION_HOLDS_C_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN MAP_EVERY EXPAND_TAC ["d"; "h"] THEN
    ASM_SMT_TAC[RING_0; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM rh_bose_signals] THEN
  MATCH_MP_TAC RH_BOSE_TAPS_SUM THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  X_GEN_TAC `a:idx->bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (d (a:idx->bool))
     :idx->(idx->num)->A`;
    `rh_signal_c (r:A ring) (rh_bose_l (TT:(A)rh_bose)) (h (a:idx->bool))
     :idx->(idx->num)->A`;
    `s:real^2`; `&0`; `&0`]
   (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
     (SPEC_ALL RH_BOSE_TAPS_RULES)))))))) THEN
  REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1];
    REMOVE_THEN "ih2" MATCH_MP_TAC THEN EXPAND_TAC "h" THEN ASM_SMT_TAC[RING_0]];
  ASM_SMT_TAC[RH_ACTIVATION_HOLDS_PAIR_SEGMENT; RH_BOSE_TAPS_RULES]]);;

let RH_BOSE_TAPS_HOLDS = prove
 (`!(r:A ring) (TT:(A)rh_bose) (z:idx->A) (s:real^2).
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\
        (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r) /\
        rh_view_holds (rh_view_center (rh_bose_label TT)) s z
        ==> rh_bose_taps r TT (rh_signal_c r (rh_bose_l TT) z)
                         (rh_pair_mk s (&0))`,
  ASM_SMT_TAC[rh_view_holds; RH_ACTIVATION_HOLDS_BASE_TAPS]);;
