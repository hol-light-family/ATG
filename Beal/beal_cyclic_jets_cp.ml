(* ========================================================================= *)
(* Beal's conjecture, the bridge: jets with algebraic values against jets    *)
(* with values in C_p. (This file is not part of the chain from the global   *)
(* inequality to the seven bounds, and Beal/beal_cyclic_h1.ml does not load  *)
(* it.)                                                                      *)
(*                                                                           *)
(* A jet is a map with algebraic values (beal_jet,                           *)
(* Beal/beal_cyclic_jets.ml), not a map with values in C_p. This file shows  *)
(* that nothing is lost: C_p is the completion pbeal_cp f of the algebraic   *)
(* numbers for an absolute value f above p (Beal/pbeal_m4_defs.ml,           *)
(* Beal/pbeal_m4_cp.ml), and                                                 *)
(*                                                                           *)
(* BEAL_JBOUND_CP: let ee be a map from the algebraic numbers to C_p with    *)
(*   norm(ee(t + u) - ee t - ee u) <= max (f t) (f u),                       *)
(*   norm(ee(t u) - t ee(u) - u ee(t)) <= f t * f u                          *)
(* (a jet with values in C_p, restricted to the algebraic numbers; for       *)
(* instance Fontaine's first-order coefficient). If beal_jbound p f x c d    *)
(* then norm(ee x) <= p^-d.                                                  *)
(*                                                                           *)
(* So a bound for all jets with algebraic values is a bound for every jet    *)
(* with values in C_p. This is the step the proof of the spectral inequality *)
(* needs from its hypothesis beal_spectral_flag_fits                         *)
(* (Beal/beal_spectral.ml).                                                  *)
(*                                                                           *)
(* Proof: choose for every algebraic t an algebraic number dd t with         *)
(* norm(ee t - dd t) <= f t, and < norm(ee t) when ee t is not zero (the     *)
(* algebraic numbers are dense, PBEAL_M4_CP_DENSE). The error is absorbed by *)
(* the two inequalities, so dd is a jet with algebraic values, and           *)
(* norm(ee x) = f(dd x) by the strict ultrametric inequality.                *)
(*                                                                           *)
(* Inputs: Beal/pbeal_m4_cp.ml (the calculus of C_p),                        *)
(* Beal/beal_cyclic_jets.ml.                                                 *)
(* Priority: num (real and complex quantities are annotated).                *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_m4_cp.ml";;
needs "Beal/beal_cyclic_jets.ml";;

prioritize_real();;
prioritize_num();;

(* If X1 - X2 - X3 in C_p is at most e in norm and each Xi is within e of    *)
(* the algebraic number ai, then a1 - a2 - a3 is at most e in norm.          *)
let BEAL_JBOUND_CP_APPROX = prove
 (`!p f a1 a2 a3 (X1:cp) X2 X3 e.
        prime p /\ pbeal_pabs p f /\
        a1 IN ring_carrier algebraic_numbers /\
        a2 IN ring_carrier algebraic_numbers /\
        a3 IN ring_carrier algebraic_numbers /\
        X1 IN ring_carrier(pbeal_cp f) /\ X2 IN ring_carrier(pbeal_cp f) /\
        X3 IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) (ring_sub (pbeal_cp f) X1 X2) X3)
        <= e /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) X1 (pbeal_cemb f a1)) <= e /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) X2 (pbeal_cemb f a2)) <= e /\
        pbeal_cnorm f (ring_sub (pbeal_cp f) X3 (pbeal_cemb f a3)) <= e
        ==> f(a1 - a2 - a3) <= e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `f(a1 - a2 - a3) =
    pbeal_cnorm f
     (ring_sub (pbeal_cp f)
        (ring_sub (pbeal_cp f) (ring_sub (pbeal_cp f) (X1:cp) X2) X3)
        (ring_sub (pbeal_cp f)
           (ring_sub (pbeal_cp f)
              (ring_sub (pbeal_cp f) X1 (pbeal_cemb f a1))
              (ring_sub (pbeal_cp f) X2 (pbeal_cemb f a2)))
           (ring_sub (pbeal_cp f) X3 (pbeal_cemb f a3))))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `pbeal_cnorm f (pbeal_cemb f (a1 - a2 - a3))` THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[PBEAL_M4_CP_CEMB_NORM; ALGEBRAIC_NUMBERS_CLOSED];
      AP_TERM_TAC] THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_CEMB_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; ALGEBRAIC_NUMBERS_CLOSED]) THEN
    PBEAL_M4_CP_RING_TAC THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC PBEAL_M4_CP_SUB_BOUND THEN EXISTS_TAC `p:num` THEN
         ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
         TRY PBEAL_M4_CP_CARRIER_TAC));;

let BEAL_JBOUND_CP = prove
 (`!p f (ee:complex->cp) x c d.
        beal_pabs p f /\
        (!t. t IN ring_carrier algebraic_numbers
             ==> ee t IN ring_carrier(pbeal_cp f)) /\
        (!t u. t IN ring_carrier algebraic_numbers /\
               u IN ring_carrier algebraic_numbers
               ==> pbeal_cnorm f
                     (ring_sub (pbeal_cp f)
                        (ring_sub (pbeal_cp f) (ee(t + u)) (ee t)) (ee u))
                   <= max (f t) (f u)) /\
        (!t u. t IN ring_carrier algebraic_numbers /\
               u IN ring_carrier algebraic_numbers
               ==> pbeal_cnorm f
                     (ring_sub (pbeal_cp f)
                        (ring_sub (pbeal_cp f) (ee(t * u))
                           (ring_mul (pbeal_cp f) (pbeal_cemb f t) (ee u)))
                        (ring_mul (pbeal_cp f) (pbeal_cemb f u) (ee t)))
                   <= f t * f u) /\
        beal_jbound p f x c d
        ==> pbeal_cnorm f (ee x) <= &p rpow (--d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PABS] THEN STRIP_TAC THEN
  PBEAL_M4_CP_FACTS_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M3_PABS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 5 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 9 (CONJUNCTS th))) THEN
  (* The value at zero. *)
  SUBGOAL_THEN `(ee:complex->cp)(Cx(&0)) IN ring_carrier(pbeal_cp f)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ALGEBRAIC_NUMBERS_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ee:complex->cp)(Cx(&0)) = ring_0(pbeal_cp f)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`Cx(&0)`; `Cx(&0)`] o check (fun th ->
      can (find_term (fun t -> t = `max`)) (concl th) &&
      can (find_term (fun t -> t = `ee:complex->cp`)) (concl th))) THEN
    ASM_SMT_TAC[ALGEBRAIC_NUMBERS_CLOSED; PBEAL_M4_CP_NORM_EQ_0;
      PBEAL_M4_CP_NORM_POS; ring_sub; RING_ADD_LZERO;
      RING_NEG; RING_NEG_EQ_0; RING_ADD_RNEG];
    ALL_TAC] THEN
  (* Algebraic approximations of the values of ee. *)
  SUBGOAL_THEN
   `!t. t IN ring_carrier algebraic_numbers
        ==> ?a. a IN ring_carrier algebraic_numbers /\
                pbeal_cnorm f
                  (ring_sub (pbeal_cp f) (ee t) (pbeal_cemb f a)) <= f t /\
                (~(ee t = ring_0(pbeal_cp f))
                 ==> pbeal_cnorm f
                       (ring_sub (pbeal_cp f) (ee t) (pbeal_cemb f a)) <
                     pbeal_cnorm f (ee t))`
  MP_TAC THENL
   [X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(ee:complex->cp) t = ring_0(pbeal_cp f)` THENL
     [ASM_SMT_TAC[ALGEBRAIC_NUMBERS_CLOSED; PBEAL_M4_CP_CEMB_0; RING_SUB_REFL;
        PBEAL_M4_CP_NORM_0];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LT_LE; PBEAL_M4_CP_DENSE; PBEAL_M4_CP_NORM_POS_LT];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `dd:complex->complex` THEN DISCH_THEN(LABEL_TAC "dd") THEN
  (* The approximations form a jet with algebraic values. *)
  SUBGOAL_THEN `beal_jet f (dd:complex->complex)` ASSUME_TAC THENL
   [REWRITE_TAC[beal_jet] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`t:complex`; `u:complex`] THEN
    STRIP_TAC THEN MATCH_MP_TAC BEAL_JBOUND_CP_APPROX THENL
     [MAP_EVERY EXISTS_TAC
       [`p:num`; `(ee:complex->cp)(t + u)`; `(ee:complex->cp) t`;
        `(ee:complex->cp) u`] THEN
      ASM_SMT_TAC[ALGEBRAIC_NUMBERS_CLOSED];
      MAP_EVERY EXISTS_TAC
       [`p:num`; `(ee:complex->cp)(t * u)`;
        `ring_mul (pbeal_cp f) (pbeal_cemb f t) ((ee:complex->cp) u)`;
        `ring_mul (pbeal_cp f) (pbeal_cemb f u) ((ee:complex->cp) t)`] THEN
      MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_CEMB_MUL) THEN
      MP_TAC(SPECL [`p:num`; `f:complex->real`] PBEAL_M4_CP_CEMB_IN) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED; RING_MUL;
                   GSYM RING_SUB_LDISTRIB] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[ALGEBRAIC_NUMBERS_CLOSED];
        ALL_TAC;
        GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM]] THEN
      MATCH_MP_TAC PBEAL_M4_CP_MUL_BOUND THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[RING_SUB; PBEAL_M4_CP_CEMB_NORM; REAL_LE_REFL]];
    ALL_TAC] THEN
  (* The bound for the jet dd gives the bound for ee. *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [beal_jbound]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [beal_vbound])
   (MP_TAC o SPEC `dd:complex->complex`)) THEN
  ASM_REWRITE_TAC[beal_vbound] THEN STRIP_TAC THEN
  REMOVE_THEN "dd" (MP_TAC o SPEC `x:complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(ee:complex->cp) x = ring_0(pbeal_cp f)` THENL
   [ASM_SMT_TAC[PBEAL_M4_CP_NORM_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `(ee:complex->cp) x`;
                `ring_sub (pbeal_cp f) ((ee:complex->cp) x)
                                       (pbeal_cemb f (dd x))`]
    PBEAL_M4_CP_SUB_STRICT) THEN
  ASM_SIMP_TAC[RING_SUB; PBEAL_M4_CP_CEMB_IN] THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f) ((ee:complex->cp) x)
      (ring_sub (pbeal_cp f) (ee x) (pbeal_cemb f (dd x))) =
    pbeal_cemb f (dd x)`
  SUBST1_TAC THENL
   [PBEAL_M4_CP_RING_TAC THEN ASM_SIMP_TAC[RING_0; PBEAL_M4_CP_CEMB_IN];
      ALL_TAC] THEN
  ASM_SMT_TAC[PBEAL_M4_CP_CEMB_NORM]);;
