(* ========================================================================= *)
(* THE DERIVATION D ON THE ALGEBRAIC NUMBERS (the two scale-invariant rules  *)
(* of a jet) AND THE FIRST-ORDER COMPARISON BEAL_FONT_CLEAR, on the ring     *)
(* pbeal_ainf p f, for every prime p.                                        *)
(*                                                                           *)
(* The tree has no homomorphism from A_inf into the dual numbers of C_p      *)
(* (that needs a splitting of the thickening of C_p; the tree lifts number   *)
(* fields, not C_p) and none is needed:                                      *)
(* - in place of the ring of dual numbers at the slot s stands the           *)
(*   THICKENING H = A_inf[1/p] / (xi_s^2) (beal_font_thk p f s, the quotient *)
(*   ring pbeal_m5_alifta_thk p f (&s) 2 of Beal/pbeal_m5_alift_a.ml), a     *)
(*   ring with a homomorphism onto C_p, the first component, induced by      *)
(*   pbeal_theta s (beal_font_dual_fst), whose kernel is xi_s H and has      *)
(*   square zero;                                                            *)
(* - the class map is beal_font_dual p f s : A_inf -> H;                     *)
(* - the constants are the classes of the ALGEBRAIC LIFTS of order 2 of      *)
(*   Beal/pbeal_m5_alift.ml: beal_font_dual_alg p f s t = the class of       *)
(*   pbeal_alift p f (&s) 2 t, a ring homomorphism from the algebraic        *)
(*   numbers to H (it is NOT the class of a constant sequence: the lift of   *)
(*   t is bracket + xi_s D);                                                 *)
(* - D t, for an algebraic number t, is the first-order coefficient          *)
(*   pbeal_del p f t for f t <= 1 and - t^2 D(1/t) otherwise (the formula    *)
(*   for the second component of the inverse of a dual number); its values   *)
(*   are in C_p. The prism needs D only at algebraic arguments.              *)
(* Used in Beal/beal_jets_prism_construction.ml (R = A_inf tensor O_K is     *)
(* beal_jets_fontaine_r k p f, g a complex embedding of the number field k): *)
(*   beal_jets_fontaine_dual_ev k p f s g is the homomorphism R -> H with    *)
(*       incl y |-> beal_font_dual p f s y,                                  *)
(*       const c |-> beal_font_dual_alg p f s (g c);                         *)
(*   BEAL_JETS_FONTAINE_FST_DUAL_EV: its first component is the evaluation   *)
(*       beal_jets_fontaine_ev k p f s g, from BEAL_FONT_FST_DUAL,           *)
(*       BEAL_FONT_FST_DUAL_ALG and BEAL_JETS_FONTAINE_PAIR_EXT;             *)
(*   BEAL_JETS_FONTAINE_DUAL_SQ (if it is 0 at w then eta^2 divides w, eta = *)
(*       beal_jets_fontaine_eta k p f s g), with BEAL_FONT_DUAL_XI: from     *)
(*       w = eta y and xi = eta z, the product of its values at xi and at y  *)
(*       is its value at z * w = 0, hence the first component of its value   *)
(*       at y is 0, that is the evaluation of y is 0 and eta divides y;      *)
(*   BEAL_JETS_FONTAINE_CLEAR: its value at the element of that statement is *)
(*       the left side of BEAL_FONT_CLEAR (with a, b the images g a, g b),   *)
(*       which is 0; then BEAL_JETS_FONTAINE_DUAL_SQ.                        *)
(*                                                                           *)
(*   beal_font_d p f t          D t, t an algebraic number (BEAL_FONT_D: its *)
(*                              values are in C_p)                           *)
(*   BEAL_FONT_D_OF             D = pbeal_del on the unit ball               *)
(*   BEAL_FONT_D_ZERO, _D_ADD, _D_MUL                                        *)
(*                              D 0 = 0 and the two rules                    *)
(*   beal_font_thk p f s        the thickening H at the slot s               *)
(*   beal_font_dual p f s       the class map (BEAL_FONT_DUAL: a ring        *)
(*                              homomorphism)                                *)
(*   beal_font_dual_alg p f s   the constants (BEAL_FONT_DUAL_ALG: a ring    *)
(*                              homomorphism)                                *)
(*   beal_font_dual_fst p f s   the first component (BEAL_FONT_DUAL_FST: a   *)
(*                              ring homomorphism)                           *)
(*   BEAL_FONT_FST_DUAL, BEAL_FONT_FST_DUAL_ALG                              *)
(*                              the first component of a class and of a      *)
(*                              constant                                     *)
(*   BEAL_FONT_DUAL_XI          the kernel of the first component is the     *)
(*                              annihilator of the class of xi_s             *)
(*   BEAL_FONT_DUAL_TEICH       the constant t is its bracket plus xi_s      *)
(*                              times any element with first component D t   *)
(*   BEAL_FONT_CLEAR            the first-order comparison                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - D is a function on the algebraic numbers (complex numbers t with        *)
(*   t IN ring_carrier algebraic_numbers) with values in pbeal_cp f. The     *)
(*   rules BEAL_FONT_D_ADD, BEAL_FONT_D_MUL are stated in the form of the    *)
(*   hypotheses of BEAL_JBOUND_CP (Beal/beal_cyclic_jets_cp.ml), so that a   *)
(*   bound for all jets gives the bound for D.                               *)
(* - In BEAL_FONT_CLEAR x is an algebraic number with f x <= 1 and           *)
(*   b = a * x for complex numbers a, b (the images of the elements of O_K   *)
(*   under the complex embedding); z is any element of the unit ball of C_p. *)
(* Further theorems: BEAL_FONT_D_COEFF_EXT, _THK, _DUAL_FST_SURJ, and the    *)
(* lemmas BEAL_FONT_D_ADD_SCALED, _D_ADD_LEMMA, BEAL_FONT_CLEAR_RING.        *)
(* Proofs. BEAL_FONT_D_ADD (scale-invariant; PBEAL_M4_DEL_ADD is additivity  *)
(* on the unit ball only): for f u <= f t and t nonzero write                *)
(* t + u = t (1 + w), u = t w with w = u / t in the unit ball; the product   *)
(* rule (PBEAL_M4_COEFF_EXT_MUL) at (t, 1 + w), (t, 1), (t, w) and           *)
(* PBEAL_M4_DEL_ADD at (1, w) give the bound f t. BEAL_FONT_D_MUL is         *)
(* PBEAL_M4_COEFF_EXT_MUL. BEAL_FONT_CLEAR: the constant b is the product of *)
(* the constants a and x (the lifts are multiplicative modulo xi_s^2), the   *)
(* constant x is its bracket plus xi_s Y with first component of Y equal to  *)
(* D x (BEAL_FONT_DUAL_TEICH, from PBEAL_M5_ALIFT_DEL), and xi_s times the   *)
(* difference of the class of the bracket of z times Y and the class of the  *)
(* bracket of z D x is 0, because the first component of that difference is  *)
(* z D x - z D x = 0 (BEAL_FONT_DUAL_XI, from PBEAL_M5_LIFT_XCONG_LAYER, the *)
(* form of PBEAL_M5_ZTH_KERNELP and PBEAL_M5_XCONG_CANCEL that applies).     *)
(*                                                                           *)
(* Inputs (prime p /\ pbeal_pabs p f only): Beal/pbeal_m4_del.ml             *)
(* (PBEAL_M4_DEL_ADD), Beal/pbeal_m4_coeff.ml (pbeal_m4_coeff_ext,           *)
(* PBEAL_M4_COEFF_EXT, _COEFF_EXT_MUL, _COEFF_DEL_0), Beal/pbeal_m5_lift.ml  *)
(* (the congruences modulo xi_s^b: PBEAL_M5_ZTH_HOM, _ZTH_SURJP,             *)
(* _LIFT_XCONG_LAYER), Beal/pbeal_m5_alift.ml with Beal/pbeal_m5_alift_a.ml  *)
(* (the thickening and the algebraic lifts: PBEAL_M5_ALIFTA_THK,             *)
(* PBEAL_M5_ALIFT, _ALIFT_ADD, _ALIFT_MUL, _ALIFT_INT, _ALIFT_DEL,           *)
(* _ALIFT_INCL); Beal/beal_lib_fontaine.ml; Beal/beal_cyclic_jets_cp.ml      *)
(* (BEAL_JBOUND_CP: the form of the two rules of D).                         *)
(* Arithmetic priority: real. Natural numbers and integers are annotated.    *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_m5_prelude.ml";;
needs "Beal/pbeal_m4_coeff.ml";;
needs "Beal/pbeal_m5_lift.ml";;
needs "Beal/pbeal_m5_alift.ml";;
needs "Beal/beal_cyclic_jets_cp.ml";;
needs "Beal/beal_lib_fontaine.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The derivation.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The derivation D, on the algebraic numbers *)
let beal_font_d = new_definition
 `beal_font_d (p:num) (f:complex->real) (t:complex) =
    if f t <= &1 then pbeal_del p f t
    else ring_neg (pbeal_cp f)
           (ring_mul (pbeal_cp f) (pbeal_cemb f (t pow 2))
                     (pbeal_del p f (inv t)))`;;

(* D is the extension of the first-order coefficient used in                 *)
(* Beal/pbeal_m4_coeff.ml                                                    *)
let BEAL_FONT_D_COEFF_EXT = prove
 (`!(p:num) (f:complex->real) (t:complex).
        beal_font_d p f t = pbeal_m4_coeff_ext p f t`,
  REWRITE_TAC[beal_font_d; pbeal_m4_coeff_ext]);;

(* Typing of D *)
let BEAL_FONT_D = prove
 (`!(p:num) (f:complex->real) (t:complex).
        beal_pabs p f /\ t IN ring_carrier algebraic_numbers
        ==> beal_font_d p f t IN ring_carrier (pbeal_cp f)`,
  REWRITE_TAC[BEAL_PABS; BEAL_FONT_D_COEFF_EXT; GSYM CONJ_ASSOC;
              PBEAL_M4_COEFF_EXT]);;

(* On the unit ball D is the first-order coefficient pbeal_del *)
let BEAL_FONT_D_OF = prove
 (`!(p:num) (f:complex->real) (t:complex).
        f t <= &1 ==> beal_font_d p f t = pbeal_del p f t`,
  SIMP_TAC[beal_font_d]);;

let BEAL_FONT_D_ZERO = prove
 (`!(p:num) (f:complex->real).
        beal_pabs p f ==> beal_font_d p f (Cx(&0)) = ring_0 (pbeal_cp f)`,
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M3_PABS_CLAUSES; beal_font_d;
    PBEAL_M4_COEFF_DEL_0]);;

(* Additivity up to the norm of t for the multiples t (1 + w), t, t w of t   *)
(* with w in the unit ball (the three product rules and the additivity of    *)
(* the first-order coefficient on the unit ball)                             *)
let BEAL_FONT_D_ADD_SCALED = prove
 (`!(p:num) (f:complex->real) (t:complex) (w:complex).
        beal_pabs p f /\
        t IN ring_carrier algebraic_numbers /\
        w IN ring_carrier algebraic_numbers /\ f w <= &1
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f)
                 (ring_sub (pbeal_cp f)
                    (beal_font_d p f (t * (Cx(&1) + w)))
                    (beal_font_d p f (t * Cx(&1))))
                 (beal_font_d p f (t * w)))
            <= f t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PABS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M3_PABS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(&1) IN ring_carrier algebraic_numbers /\
    Cx(&1) + w IN ring_carrier algebraic_numbers /\
    t * (Cx(&1) + w) IN ring_carrier algebraic_numbers /\
    t * Cx(&1) IN ring_carrier algebraic_numbers /\
    t * w IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `f (Cx(&1) + w) <= &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `t:complex`; `Cx(&1) + w`]
    PBEAL_M4_COEFF_EXT_MUL) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `t:complex`; `Cx(&1)`]
    PBEAL_M4_COEFF_EXT_MUL) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `t:complex`; `w:complex`]
    PBEAL_M4_COEFF_EXT_MUL) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `Cx(&1)`; `w:complex`]
    PBEAL_M4_DEL_ADD) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; GSYM BEAL_FONT_D_COEFF_EXT; GSYM BEAL_FONT_D_OF;
    PBEAL_M4_CP_CEMB_ADD; PBEAL_M4_CP_CEMB_1; REAL_MUL_RID] THEN
  MAP_EVERY ABBREV_TAC
   [`A1 = beal_font_d p f (t * (Cx(&1) + w))`;
    `A2 = beal_font_d p f (t * Cx(&1))`;
    `A3 = beal_font_d p f (t * w)`;
    `B1 = beal_font_d p f (Cx(&1) + w)`;
    `B2 = beal_font_d p f (Cx(&1))`;
    `B3 = beal_font_d p f w`;
    `C = beal_font_d p f t`;
    `ct = pbeal_cemb f t`; `cw = pbeal_cemb f w`] THEN
  SUBGOAL_THEN
   `A1 IN ring_carrier (pbeal_cp f) /\ A2 IN ring_carrier (pbeal_cp f) /\
    A3 IN ring_carrier (pbeal_cp f) /\ B1 IN ring_carrier (pbeal_cp f) /\
    B2 IN ring_carrier (pbeal_cp f) /\ B3 IN ring_carrier (pbeal_cp f) /\
    C IN ring_carrier (pbeal_cp f) /\ ct IN ring_carrier (pbeal_cp f) /\
    cw IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f ct = f (t:complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_FONT_D; BEAL_PABS; PBEAL_M4_CP_CEMB_IN;
     PBEAL_M4_CP_CEMB_NORM];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f) (ring_sub (pbeal_cp f) A1 A2) A3 =
    ring_add (pbeal_cp f)
     (ring_sub (pbeal_cp f)
        (ring_sub (pbeal_cp f) A1
          (ring_add (pbeal_cp f) (ring_mul (pbeal_cp f) ct B1)
            (ring_mul (pbeal_cp f)
               (ring_add (pbeal_cp f) (ring_1 (pbeal_cp f)) cw) C)))
        (ring_add (pbeal_cp f)
          (ring_sub (pbeal_cp f) A2
            (ring_add (pbeal_cp f) (ring_mul (pbeal_cp f) ct B2)
              (ring_mul (pbeal_cp f) (ring_1 (pbeal_cp f)) C)))
          (ring_sub (pbeal_cp f) A3
            (ring_add (pbeal_cp f) (ring_mul (pbeal_cp f) ct B3)
              (ring_mul (pbeal_cp f) cw C)))))
     (ring_mul (pbeal_cp f) ct
        (ring_sub (pbeal_cp f) B1 (ring_add (pbeal_cp f) B2 B3)))`
  SUBST1_TAC THENL [PBEAL_M4_CP_RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC PBEAL_M4_COEFF_ULTRA THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[PBEAL_M4_CP_CARRIER] THEN
  CONJ_TAC THENL [PBEAL_M4_CP_CARRIER_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LMUL];
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_LMUL];
    ASM_SIMP_TAC[PBEAL_M4_CP_MUL_LE; PBEAL_M4_CP_CARRIER; REAL_LE_REFL]]);;

(* BEAL_FONT_D_ADD when the norm of u is at most that of t *)
let BEAL_FONT_D_ADD_LEMMA = prove
 (`!(p:num) (f:complex->real) (t:complex) (u:complex).
        beal_pabs p f /\
        t IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers /\ f u <= f t
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f)
                 (ring_sub (pbeal_cp f) (beal_font_d p f (t + u))
                                        (beal_font_d p f t))
                 (beal_font_d p f u))
            <= f t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  ASM_CASES_TAC `t = Cx(&0)` THENL
   [ASM_SMT_TAC[COMPLEX_ADD_LID; BEAL_FONT_D_ZERO; RING_SUB_REFL; RING_0;
     PBEAL_M4_CP_NORM_0; PBEAL_M3_PABS_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `t:complex`; `u / t:complex`]
    BEAL_FONT_D_ADD_SCALED) THEN
  SUBGOAL_THEN
   `t * (Cx(&1) + u / t) = t + u /\ t * Cx(&1) = t /\ t * u / t = u`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(t = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LDIV_EQ; PBEAL_M3_PABS_CLAUSES]);;

let BEAL_FONT_D_ADD = prove
 (`!(p:num) (f:complex->real) (t:complex) (u:complex).
        beal_pabs p f /\
        t IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f)
                 (ring_sub (pbeal_cp f) (beal_font_d p f (t + u))
                                        (beal_font_d p f t))
                 (beal_font_d p f u))
            <= max (f t) (f u)`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(SPECL [`(f:complex->real) u`; `(f:complex->real) t`]
    REAL_LE_TOTAL) THENL
   [ASM_SMT_TAC[BEAL_FONT_D_ADD_LEMMA];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `u:complex`; `t:complex`]
    BEAL_FONT_D_ADD_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `u + t:complex = t + u` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (pbeal_cp f)
      (ring_sub (pbeal_cp f) (beal_font_d p f (t + u)) (beal_font_d p f u))
      (beal_font_d p f t) =
    ring_sub (pbeal_cp f)
      (ring_sub (pbeal_cp f) (beal_font_d p f (t + u)) (beal_font_d p f t))
      (beal_font_d p f u)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `beal_font_d p f (t + u) IN ring_carrier (pbeal_cp f) /\
      beal_font_d p f t IN ring_carrier (pbeal_cp f) /\
      beal_font_d p f u IN ring_carrier (pbeal_cp f)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC BEAL_FONT_D THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
      PBEAL_M3_ALG_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
    PBEAL_M4_CP_RING_TAC;
    REAL_ARITH_TAC]);;

let BEAL_FONT_D_MUL = prove
 (`!(p:num) (f:complex->real) (t:complex) (u:complex).
        beal_pabs p f /\
        t IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f)
                 (ring_sub (pbeal_cp f) (beal_font_d p f (t * u))
                    (ring_mul (pbeal_cp f) (pbeal_cemb f t)
                                           (beal_font_d p f u)))
                 (ring_mul (pbeal_cp f) (pbeal_cemb f u)
                                        (beal_font_d p f t)))
            <= f t * f u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PABS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M3_PABS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_COEFF_EXT_MUL) THEN
  ASM_SIMP_TAC[BEAL_FONT_D_COEFF_EXT] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= a ==> x <= a`) THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `pbeal_m4_coeff_ext p f (t * u) IN ring_carrier (pbeal_cp f) /\
    pbeal_m4_coeff_ext p f t IN ring_carrier (pbeal_cp f) /\
    pbeal_m4_coeff_ext p f u IN ring_carrier (pbeal_cp f) /\
    pbeal_cemb f t IN ring_carrier (pbeal_cp f) /\
    pbeal_cemb f u IN ring_carrier (pbeal_cp f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PBEAL_M4_COEFF_EXT; PBEAL_M4_CP_CEMB_IN] THEN
    MATCH_MP_TAC PBEAL_M4_COEFF_EXT THEN ASM_REWRITE_TAC[] THEN
    PBEAL_M3_ALG_TAC;
    ALL_TAC] THEN
  PBEAL_M4_CP_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The thickening at the slot s in place of the dual numbers.                *)
(* ------------------------------------------------------------------------- *)

(* The thickening H at the slot s *)
let beal_font_thk = new_definition
 `beal_font_thk (p:num) (f:complex->real) (s:num) =
    pbeal_m5_alifta_thk p f (&s) 2`;;

(* The class map into the thickening *)
let beal_font_dual = new_definition
 `beal_font_dual (p:num) (f:complex->real) (s:num) (x:int->cp) =
    pbeal_m5_alifta_cls p f (&s) 2 x`;;

(* The constants: the class of the algebraic lift of order 2 of an algebraic *)
(* number                                                                    *)
let beal_font_dual_alg = new_definition
 `beal_font_dual_alg (p:num) (f:complex->real) (s:num) (t:complex) =
    pbeal_m5_alifta_cls p f (&s) 2 (pbeal_alift p f (&s) 2 t)`;;

let beal_font_dual_fst = new_definition
 `beal_font_dual_fst (p:num) (f:complex->real) (s:num)
                     (X:(int->cp)->bool) =
    pbeal_zth (&s)
      (@x. x IN ring_carrier (pbeal_ainfp p f) /\
           pbeal_m5_alifta_cls p f (&s) 2 x = X)`;;

(* The elements of the thickening are the classes of the elements of         *)
(* A_inf[1/p]; two classes are equal iff the elements are congruent modulo   *)
(* xi_s^2                                                                    *)
let BEAL_FONT_THK = prove
 (`!(p:num) (f:complex->real) (s:num).
        beal_pabs p f
        ==> ring_homomorphism (pbeal_ainfp p f,beal_font_thk p f s)
                              (beal_font_dual p f s) /\
            (!X. X IN ring_carrier (beal_font_thk p f s) <=>
                 ?x. x IN ring_carrier (pbeal_ainfp p f) /\
                     X = beal_font_dual p f s x) /\
            (!x y. x IN ring_carrier (pbeal_ainfp p f) /\
                   y IN ring_carrier (pbeal_ainfp p f)
                   ==> (beal_font_dual p f s x = beal_font_dual p f s y <=>
                        pbeal_xcong p f (&s) 2 x y)) /\
            (!x. x IN ring_carrier (pbeal_ainfp p f)
                 ==> beal_font_dual_fst p f s (beal_font_dual p f s x) =
                     pbeal_zth (&s) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_PABS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_font_dual p f s = pbeal_m5_alifta_cls p f (&s) 2`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[beal_font_dual];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PBEAL_M5_ALIFTA_THK; beal_font_thk] THEN
  X_GEN_TAC `x:int->cp` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_font_dual_fst] THEN
  MATCH_MP_TAC PBEAL_M5_XCONG_ZTH THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `f:complex->real`; `2`] THEN
  ASM_SMT_TAC[PBEAL_M5_ALIFTA_THK]);;

(* The class map is a ring homomorphism on A_inf *)
let BEAL_FONT_DUAL = prove
 (`!(p:num) (f:complex->real) (s:num).
        beal_pabs p f
        ==> ring_homomorphism (pbeal_ainf p f,beal_font_thk p f s)
                              (beal_font_dual p f s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(ISPECL [`pbeal_ainf p f`; `pbeal_ainfp p f`; `beal_font_thk p f s`;
                 `\x:int->cp. x`; `beal_font_dual p f s`]
    RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[PBEAL_M5_ALIFT_INCL; BEAL_FONT_THK; o_DEF; ETA_AX]);;

(* The constants: a ring homomorphism from the algebraic numbers *)
let BEAL_FONT_DUAL_ALG = prove
 (`!(p:num) (f:complex->real) (s:num).
        beal_pabs p f
        ==> ring_homomorphism (algebraic_numbers,beal_font_thk p f s)
                              (beal_font_dual_alg p f s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPEC_ALL BEAL_FONT_THK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. beal_font_dual_alg p f s t =
        beal_font_dual p f s (pbeal_alift p f (&s) 2 t)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_font_dual_alg; beal_font_dual]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier algebraic_numbers /\
          y IN ring_carrier algebraic_numbers
          ==> beal_font_dual_alg p f s (x + y) =
              ring_add (beal_font_thk p f s)
                (beal_font_dual_alg p f s x) (beal_font_dual_alg p f s y) /\
              beal_font_dual_alg p f s (x * y) =
              ring_mul (beal_font_thk p f s)
                (beal_font_dual_alg p f s x) (beal_font_dual_alg p f s y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    (let th = ASSUME
      `ring_homomorphism (pbeal_ainfp p f,beal_font_thk p f s)
                         (beal_font_dual p f s)` in
     ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th);
                  GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                    PBEAL_M5_ALIFT]) THEN
    SUBGOAL_THEN
     `x + y IN ring_carrier algebraic_numbers /\
      x * y IN ring_carrier algebraic_numbers`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN PBEAL_M3_ALG_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; PBEAL_M5_ALIFT_ADD; PBEAL_M5_ALIFT_MUL;
      PBEAL_M5_ALIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_font_dual_alg p f s (Cx(&0)) = ring_0 (beal_font_thk p f s) /\
    beal_font_dual_alg p f s (Cx(&1)) = ring_1 (beal_font_thk p f s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    (let th = ASSUME
      `ring_homomorphism (pbeal_ainfp p f,beal_font_thk p f s)
                         (beal_font_dual p f s)` in
     REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
                 GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `&s:int`; `2`; `&0:int`]
      PBEAL_M5_ALIFT_INT) THEN
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `&s:int`; `2`; `&1:int`]
      PBEAL_M5_ALIFT_INT) THEN
    REWRITE_TAC[int_of_num_th; RING_OF_INT_OF_NUM; RING_OF_NUM_0;
                RING_OF_NUM_1] THEN
    SUBGOAL_THEN
     `Cx(&0) IN ring_carrier algebraic_numbers /\
      Cx(&1) IN ring_carrier algebraic_numbers`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN PBEAL_M3_ALG_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_0; RING_1; PBEAL_M5_ALIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier algebraic_numbers
        ==> beal_font_dual_alg p f s x IN
            ring_carrier (beal_font_thk p f s)`
  ASSUME_TAC THENL [ASM_MESON_TAC[PBEAL_M5_ALIFT]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_eq(snd(dest_forall(concl th))))) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    CONJUNCT2 ALGEBRAIC_NUMBERS] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_LNEG_UNIQUE THEN
  SUBGOAL_THEN `--x IN ring_carrier algebraic_numbers` ASSUME_TAC THENL
   [PBEAL_M3_ALG_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_ADD_RINV]);;

(* The first component is a ring homomorphism *)
let BEAL_FONT_DUAL_FST = prove
 (`!(p:num) (f:complex->real) (s:num).
        beal_pabs p f
        ==> ring_homomorphism (beal_font_thk p f s,pbeal_cp f)
                              (beal_font_dual_fst p f s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `&s:int`] PBEAL_M5_ZTH_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`p:num`; `f:complex->real`; `&s:int`; `2`; `pbeal_cp f`;
                 `pbeal_zth (&s)`] PBEAL_M5_ALIFTA_THK_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[ring_epimorphism; ring_homomorphism; IN_IMAGE;
       PBEAL_M5_ZTH_SURJP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PBEAL_M5_ALIFTA_THK] THEN
    X_GEN_TAC `x:int->cp` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `q:int->cp` STRIP_ASSUME_TAC)) THEN
    (let th = ASSUME
      `ring_homomorphism (pbeal_ainfp p f,pbeal_cp f) (pbeal_zth (&s))` in
     ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                  MATCH_MP RING_HOMOMORPHISM_POW th; PBEAL_M5_ALIFTA_XI]) THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    MP_TAC(ASSUME
      `ring_homomorphism (pbeal_ainfp p f,pbeal_cp f) (pbeal_zth (&s))`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_FONT_THK; beal_font_thk; RING_HOMOMORPHISM_EQ;
    ring_epimorphism; beal_font_dual]);;

(* The first component is onto C_p *)
let BEAL_FONT_DUAL_FST_SURJ = prove
 (`!(p:num) (f:complex->real) (s:num) (y:cp).
        beal_pabs p f /\ y IN ring_carrier (pbeal_cp f)
        ==> ?Y. Y IN ring_carrier (beal_font_thk p f s) /\
                beal_font_dual_fst p f s Y = y`,
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M5_ZTH_SURJP; BEAL_FONT_THK]);;

(* The first component of the class of x is theta at the shift s *)
let BEAL_FONT_FST_DUAL = prove
 (`!(p:num) (f:complex->real) (s:num) (x:int->cp).
        beal_pabs p f /\ x IN ring_carrier (pbeal_ainf p f)
        ==> beal_font_dual_fst p f s (beal_font_dual p f s x) =
            pbeal_theta s x`,
  ASM_SMT_TAC[BEAL_PABS; BEAL_FONT_THK; PBEAL_M5_LIFT_AINF_AINFP;
    PBEAL_M5_ZTH_NUM]);;

(* The first component of a constant: a constant lies above itself *)
let BEAL_FONT_FST_DUAL_ALG = prove
 (`!(p:num) (f:complex->real) (s:num) (t:complex).
        beal_pabs p f /\ t IN ring_carrier algebraic_numbers
        ==> beal_font_dual_fst p f s (beal_font_dual_alg p f s t) =
            pbeal_cemb f t`,
  ASM_SMT_TAC[BEAL_PABS; PBEAL_M5_ALIFT; beal_font_dual_alg; beal_font_dual;
    BEAL_FONT_THK]);;

(* The kernel of the first component is the annihilator of the class of xi_s *)
let BEAL_FONT_DUAL_XI = prove
 (`!(p:num) (f:complex->real) (s:num) (Y:(int->cp)->bool).
        beal_pabs p f /\ Y IN ring_carrier (beal_font_thk p f s)
        ==> (ring_mul (beal_font_thk p f s)
               (beal_font_dual p f s (pbeal_xi p f s)) Y =
             ring_0 (beal_font_thk p f s) <=>
             beal_font_dual_fst p f s Y = ring_0 (pbeal_cp f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPEC_ALL BEAL_FONT_THK) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(Y:(int->cp)->bool) IN ring_carrier (beal_font_thk p f s)` THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int->cp`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `pbeal_xi p f s IN ring_carrier (pbeal_ainfp p f) /\
    pbeal_zxi p f (&s) = pbeal_xi p f s /\
    pbeal_zth (&s) (ring_0 (pbeal_ainfp p f)) = ring_0 (pbeal_cp f)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PBEAL_M5_ZXI_NUM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PBEAL_M5_LIFT_ZXI_IN; PBEAL_M5_ZXI_NUM];
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_SIMP_TAC[PBEAL_M5_ZTH_HOM]];
    ALL_TAC] THEN
  (let th = ASSUME
    `ring_homomorphism (pbeal_ainfp p f,beal_font_thk p f s)
                       (beal_font_dual p f s)` in
   ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                GSYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_0] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `&s:int`; `1`; `c:int->cp`;
                `ring_0 (pbeal_ainfp p f)`] PBEAL_M5_LIFT_XCONG_LAYER) THEN
  ASM_SMT_TAC[RING_0; RING_POW_1; RING_MUL_RZERO]);;

(* The constant t (with f t <= 1) is the class of its bracket plus the class *)
(* of xi_s times any element with first component D t                        *)
let BEAL_FONT_DUAL_TEICH = prove
 (`!(p:num) (f:complex->real) (s:num) (t:complex) (Y:(int->cp)->bool).
        beal_pabs p f /\
        t IN ring_carrier algebraic_numbers /\ f t <= &1 /\
        Y IN ring_carrier (beal_font_thk p f s) /\
        beal_font_dual_fst p f s Y = beal_font_d p f t
        ==> beal_font_dual_alg p f s t =
            ring_add (beal_font_thk p f s)
              (beal_font_dual p f s (beal_font_br p f s (pbeal_cemb f t)))
              (ring_mul (beal_font_thk p f s)
                 (beal_font_dual p f s (pbeal_xi p f s)) Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  UNDISCH_TAC `(Y:(int->cp)->bool) IN ring_carrier (beal_font_thk p f s)` THEN
  ASM_SIMP_TAC[BEAL_FONT_THK] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int->cp`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  UNDISCH_TAC
   `beal_font_dual_fst p f s (beal_font_dual p f s c) =
    beal_font_d p f t` THEN
  ASM_SIMP_TAC[BEAL_FONT_D_OF; BEAL_FONT_THK] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:num`; `t:complex`;
                `c:int->cp`] PBEAL_M5_ALIFT_DEL) THEN
  ASM_SMT_TAC[PBEAL_M5_LIFT_ZXI_IN; PBEAL_M5_ZXI_NUM; PBEAL_M5_LIFT_AINF_AINFP;
    PBEAL_M4_THETA_BRK; PBEAL_M5_ALIFT; BEAL_FONT_BR_CEMB; beal_font_dual_alg;
    beal_font_dual; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_ADD; RING_MUL;
    RING_ADD; BEAL_FONT_THK]);;

(* The ring identity behind BEAL_FONT_CLEAR *)
let BEAL_FONT_CLEAR_RING = prove
 (`!(r:A ring) a z x0 xi y t1.
      a IN ring_carrier r /\ z IN ring_carrier r /\ x0 IN ring_carrier r /\
      xi IN ring_carrier r /\ y IN ring_carrier r /\ t1 IN ring_carrier r /\
      ring_mul r xi (ring_sub r (ring_mul r z y) t1) = ring_0 r
      ==> ring_sub r
            (ring_mul r z (ring_mul r a (ring_add r x0 (ring_mul r xi y))))
            (ring_mul r a (ring_add r (ring_mul r z x0) (ring_mul r xi t1))) =
          ring_0 r`,
  RING_TAC);;

(* The first-order comparison. With [y] the class of beal_font_br p f s y    *)
(* and a, b the constants of the algebraic numbers a, b:                     *)
(*   [z] * b - a * ([z] * [x] + xi_s * [z * D x])                            *)
(* is zero in the thickening when b = a * x                                  *)
let BEAL_FONT_CLEAR = prove
 (`!(p:num) (f:complex->real) (s:num) (a:complex) (b:complex) (x:complex)
    (z:cp).
        beal_pabs p f /\
        a IN ring_carrier algebraic_numbers /\
        b IN ring_carrier algebraic_numbers /\
        x IN ring_carrier algebraic_numbers /\ f x <= &1 /\
        z IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f z <= &1 /\
        pbeal_cnorm f (ring_mul (pbeal_cp f) z (beal_font_d p f x)) <= &1 /\
        b = a * x
        ==> ring_sub (beal_font_thk p f s)
              (ring_mul (beal_font_thk p f s)
                 (beal_font_dual p f s (beal_font_br p f s z))
                 (beal_font_dual_alg p f s b))
              (ring_mul (beal_font_thk p f s)
                 (beal_font_dual_alg p f s a)
                 (ring_add (beal_font_thk p f s)
                    (ring_mul (beal_font_thk p f s)
                       (beal_font_dual p f s (beal_font_br p f s z))
                       (beal_font_dual p f s
                          (beal_font_br p f s (pbeal_cemb f x))))
                    (ring_mul (beal_font_thk p f s)
                       (beal_font_dual p f s (pbeal_xi p f s))
                       (beal_font_dual p f s
                          (beal_font_br p f s
                             (ring_mul (pbeal_cp f) z
                                       (beal_font_d p f x))))))) =
            ring_0 (beal_font_thk p f s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_PABS]) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `x:complex`] BEAL_FONT_D) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `dx = beal_font_d p f x` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:num`; `dx:cp`]
    BEAL_FONT_DUAL_FST_SURJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y:(int->cp)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `s:num`; `x:complex`;
                `Y:(int->cp)->bool`] BEAL_FONT_DUAL_TEICH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_FONT_DUAL_ALG) THEN
  MP_TAC(SPEC_ALL BEAL_FONT_DUAL) THEN
  MP_TAC(SPEC_ALL BEAL_FONT_DUAL_FST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_font_dual_alg p f s (a * x) =
    ring_mul (beal_font_thk p f s) (beal_font_dual_alg p f s a)
                                   (beal_font_dual_alg p f s x)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; ALGEBRAIC_NUMBERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BEAL_FONT_CLEAR_RING THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier (pbeal_ainf p f)
         ==> beal_font_dual p f s c IN ring_carrier (beal_font_thk p f s)) /\
    (!t. t IN ring_carrier algebraic_numbers
         ==> beal_font_dual_alg p f s t IN
             ring_carrier (beal_font_thk p f s)) /\
    (!y. beal_font_br p f s y IN ring_carrier (pbeal_ainf p f)) /\
    pbeal_xi p f s IN ring_carrier (pbeal_ainf p f)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism (pbeal_ainf p f,beal_font_thk p f s)
                       (beal_font_dual p f s)`) THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      MP_TAC(ASSUME `ring_homomorphism (algebraic_numbers,beal_font_thk p f s)
                       (beal_font_dual_alg p f s)`) THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ASM_SMT_TAC[BEAL_FONT_T; BEAL_FONT_BR_MEM];
      ASM_SIMP_TAC[BEAL_FONT_XI]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (pbeal_cp f) z dx IN ring_carrier (pbeal_cp f)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_FONT_DUAL_XI; RING_SUB; RING_MUL; RING_HOMOMORPHISM_SUB;
    RING_HOMOMORPHISM_MUL; BEAL_FONT_FST_DUAL; BEAL_FONT_BR_SPEC;
    RING_SUB_REFL]);;

type_invention_error := false;;
