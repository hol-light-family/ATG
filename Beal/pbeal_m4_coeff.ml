(* ========================================================================= *)
(* The first-order coefficient on all algebraic numbers: the extension of    *)
(* pbeal_del (its laws are in Beal/pbeal_m4_del.ml) and its product rule.    *)
(*                                                                           *)
(* Source: BEAL Lemma 4.1 and the normalization after the definition of the  *)
(* coefficient (Section 4.3).                                                *)
(*                                                                           *)
(* Statement (p a prime, f an absolute value above p: pbeal_pabs p f):       *)
(* - PBEAL_M4_COEFF_EXT_MUL: for all algebraic t, u,                         *)
(*   |ext(t u) - t ext(u) - u ext(t)| <= f(t u) in C_p, where ext is the     *)
(*   extension pbeal_m4_coeff_ext p f.                                       *)
(*                                                                           *)
(* Proof. Of the files Beal/pbeal_m4_*.ml before this one it uses only the   *)
(* statements PBEAL_M4_CP (Beal/pbeal_m4_cp.ml), PBEAL_M4_DEL and            *)
(* PBEAL_M4_DEL_MUL (Beal/pbeal_m4_del.ml).                                  *)
(* - pbeal_m4_coeff_ext p f t is del(t) for integral t (f t <= 1) and        *)
(*   - t^2 del(1/t) otherwise (then 1/t is integral).                        *)
(* - PBEAL_M4_COEFF_EXT_MUL: the product rule modulo t u O for the extension *)
(*   and ALL algebraic t, u (zero included). Each case is one instance of    *)
(*   PBEAL_M4_DEL_MUL multiplied by an algebraic number c (the lemma         *)
(*   PBEAL_M4_COEFF_STEP):                                                   *)
(*     t, u integral:                     the rule for (t, u), c = 1;        *)
(*     t not, u and t u integral:         (1/t, t u),       c = - t;         *)
(*     t and t u not, u integral:         (1/(t u), u),     c = u t^2;       *)
(*     t and u not integral:              (1/t, 1/u),       c = - (t u)^2;   *)
(*     t integral, u not: the two cases before with t and u exchanged.       *)
(*   The identities in C_p are instances of identities in a commutative ring *)
(*   (PBEAL_M4_COEFF_RING_B, _C1, _C2) whose hypotheses are images under the *)
(*   embedding of identities between algebraic numbers.                      *)
(* - PBEAL_M4_COEFF_DEL_0: del(0) = 0, from PBEAL_M4_DEL_MUL at (0,0). So no *)
(*   rule at 0 is missing from Beal/pbeal_m4_del.ml.                         *)
(* Lemmas that may serve elsewhere: PBEAL_M4_COEFF_EMB (pbeal_cemb f on the  *)
(* complex operations), PBEAL_M4_COEFF_SCALE (|c m| <= f(c w) if |m| <=      *)
(* f w), PBEAL_M4_COEFF_ULTRA (the ultrametric inequality for four terms),   *)
(* PBEAL_M4_COEFF_TRANSFER, _TRANSFER_1, _TRANSFER_2 (products of algebraic  *)
(* numbers carried into C_p), PBEAL_M4_COEFF_DEL_0.                          *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 23 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_m4_prelude.ml";;
needs "Beal/pbeal_defs.ml";;

needs "Beal/pbeal_local_defs.ml";;
needs "Beal/pbeal_m4_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/pbeal_m3_coeff_a.ml";;
needs "Beal/pbeal_m4_cp.ml";;
needs "Beal/pbeal_m4_roots.ml";;
needs "Beal/pbeal_m4_ainf.ml";;
needs "Beal/pbeal_m4_theta.ml";;
needs "Beal/pbeal_m4_del.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The embedding of the algebraic numbers in terms of the complex            *)
(* operations, and a tactic that puts these clauses (labels e0, e1, ein,     *)
(* enorm, eneg, eadd, esub, emul), the clauses of PBEAL_M4_CP and those of   *)
(* PBEAL_M3_PABS_CLAUSES among the assumptions of a goal that has the        *)
(* assumptions prime p and pbeal_pabs p f.                                   *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_COEFF_EMB = prove
 (`!p f. prime p /\ pbeal_pabs p f
        ==> pbeal_cemb f (Cx(&0)) = ring_0(pbeal_cp f) /\
            pbeal_cemb f (Cx(&1)) = ring_1(pbeal_cp f) /\
            (!t. t IN ring_carrier algebraic_numbers
                 ==> pbeal_cemb f t IN ring_carrier(pbeal_cp f)) /\
            (!t. t IN ring_carrier algebraic_numbers
                 ==> pbeal_cnorm f (pbeal_cemb f t) = f t) /\
            (!t. t IN ring_carrier algebraic_numbers
                 ==> pbeal_cemb f (--t) =
                     ring_neg (pbeal_cp f) (pbeal_cemb f t)) /\
            (!t u. t IN ring_carrier algebraic_numbers /\
                   u IN ring_carrier algebraic_numbers
                   ==> pbeal_cemb f (t + u) =
                       ring_add (pbeal_cp f) (pbeal_cemb f t)
                                             (pbeal_cemb f u)) /\
            (!t u. t IN ring_carrier algebraic_numbers /\
                   u IN ring_carrier algebraic_numbers
                   ==> pbeal_cemb f (t - u) =
                       ring_sub (pbeal_cp f) (pbeal_cemb f t)
                                             (pbeal_cemb f u)) /\
            (!t u. t IN ring_carrier algebraic_numbers /\
                   u IN ring_carrier algebraic_numbers
                   ==> pbeal_cemb f (t * u) =
                       ring_mul (pbeal_cp f) (pbeal_cemb f t)
                                             (pbeal_cemb f u))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PBEAL_M4_CP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[CONJUNCT2 ALGEBRAIC_NUMBERS; ALGEBRAIC_NUMBERS_ARITH;
              SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let PBEAL_M4_COEFF_SETUP_TAC : tactic =
  SUBGOAL_THEN `prime p /\ pbeal_pabs p f` (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP PBEAL_M4_CP th) THEN
    MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
     (zip ["e0"; "e1"; "ein"; "enorm"; "eneg"; "eadd"; "esub"; "emul"]
          (CONJUNCTS(MATCH_MP PBEAL_M4_COEFF_EMB th))))
  THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  PBEAL_M3_PABS_LABEL_TAC;;

(* Membership in C_p of a term built by the ring operations, the leaves by   *)
(* the assumptions, the closure of the algebraic numbers and ths.            *)

let PBEAL_M4_COEFF_IN_TAC (ths:thm list) : tactic =
  REPEAT(FIRST [MATCH_MP_TAC RING_SUB; MATCH_MP_TAC RING_ADD;
                MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_NEG; CONJ_TAC]) THEN
  ASM_SIMP_TAC(ALGEBRAIC_NUMBERS_CLOSED::ths);;

(* ------------------------------------------------------------------------- *)
(* Products of algebraic numbers carried into C_p.                           *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_COEFF_TRANSFER = prove
 (`!p f x y z w.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier algebraic_numbers /\
        y IN ring_carrier algebraic_numbers /\
        z IN ring_carrier algebraic_numbers /\
        w IN ring_carrier algebraic_numbers /\
        x * y = z * w
        ==> ring_mul (pbeal_cp f) (pbeal_cemb f x) (pbeal_cemb f y) =
            ring_mul (pbeal_cp f) (pbeal_cemb f z) (pbeal_cemb f w)`,
  ASM_SMT_TAC[PBEAL_M4_COEFF_EMB]);;

let PBEAL_M4_COEFF_TRANSFER_1 = prove
 (`!p f x y.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier algebraic_numbers /\
        y IN ring_carrier algebraic_numbers /\
        x * y = Cx(&1)
        ==> ring_mul (pbeal_cp f) (pbeal_cemb f x) (pbeal_cemb f y) =
            ring_1(pbeal_cp f)`,
  ASM_SMT_TAC[PBEAL_M4_COEFF_EMB]);;

let PBEAL_M4_COEFF_TRANSFER_2 = prove
 (`!p f x y z.
        prime p /\ pbeal_pabs p f /\
        x IN ring_carrier algebraic_numbers /\
        y IN ring_carrier algebraic_numbers /\
        x * y = z
        ==> ring_mul (pbeal_cp f) (pbeal_cemb f x) (pbeal_cemb f y) =
            pbeal_cemb f z`,
  ASM_SMT_TAC[PBEAL_M4_COEFF_EMB]);;

(* ------------------------------------------------------------------------- *)
(* Norms: an algebraic multiple of an element with a bound f w, and the      *)
(* ultrametric inequality for four terms.                                    *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_COEFF_SCALE = prove
 (`!p f c w m.
        prime p /\ pbeal_pabs p f /\
        c IN ring_carrier algebraic_numbers /\
        w IN ring_carrier algebraic_numbers /\
        m IN ring_carrier(pbeal_cp f) /\ pbeal_cnorm f m <= f w
        ==> pbeal_cnorm f (ring_mul (pbeal_cp f) (pbeal_cemb f c) m)
            <= f(c * w)`,
  REPEAT STRIP_TAC THEN PBEAL_M4_COEFF_SETUP_TAC THEN
  MP_TAC(ISPECL [`pbeal_cp f`; `pbeal_cnorm f`; `pbeal_cemb f c`; `m:cp`]
    ABSOLUTE_VALUE_MUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]);;

let PBEAL_M4_COEFF_ULTRA = prove
 (`!p f x1 x2 x3 x4 r.
        prime p /\ pbeal_pabs p f /\
        x1 IN ring_carrier(pbeal_cp f) /\ x2 IN ring_carrier(pbeal_cp f) /\
        x3 IN ring_carrier(pbeal_cp f) /\ x4 IN ring_carrier(pbeal_cp f) /\
        pbeal_cnorm f x1 <= r /\ pbeal_cnorm f x2 <= r /\
        pbeal_cnorm f x3 <= r /\ pbeal_cnorm f x4 <= r
        ==> pbeal_cnorm f
              (ring_add (pbeal_cp f)
                 (ring_sub (pbeal_cp f) x1 (ring_add (pbeal_cp f) x2 x3)) x4)
            <= r`,
  ASM_SMT_TAC[PBEAL_M4_CP; NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND; RING_SUB;
    RING_ADD; NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient of 0 vanishes (PBEAL_M4_DEL_MUL at t = u = 0).            *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_COEFF_DEL_0 = prove
 (`!p f. prime p /\ pbeal_pabs p f
        ==> pbeal_del p f (Cx(&0)) = ring_0(pbeal_cp f)`,
  REPEAT STRIP_TAC THEN PBEAL_M4_COEFF_SETUP_TAC THEN
  SUBGOAL_THEN `pbeal_del p f (Cx(&0)) IN ring_carrier(pbeal_cp f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PBEAL_M4_DEL THEN
    ASM_REWRITE_TAC[ALGEBRAIC_NUMBERS_CLOSED; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `f:complex->real`; `Cx(&0)`; `Cx(&0)`]
    PBEAL_M4_DEL_MUL) THEN
  ASM_REWRITE_TAC[ALGEBRAIC_NUMBERS_CLOSED; REAL_POS; COMPLEX_MUL_LZERO] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0; RING_SUB_RZERO] THEN
  MP_TAC(ISPECL [`pbeal_cp f`; `pbeal_cnorm f`; `pbeal_del p f (Cx(&0))`]
    ABSOLUTE_VALUE_POS) THEN
  ASM_SIMP_TAC[GSYM ABSOLUTE_VALUE_EQ_0] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* One instance of the product rule of Beal/pbeal_m4_del.ml, for integral a  *)
(* and b with a b = w, multiplied by an algebraic number c with c w = v or   *)
(* - v.                                                                      *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_COEFF_STEP = prove
 (`!p f a b c w v x.
        prime p /\ pbeal_pabs p f /\
        a IN ring_carrier algebraic_numbers /\ f a <= &1 /\
        b IN ring_carrier algebraic_numbers /\ f b <= &1 /\
        c IN ring_carrier algebraic_numbers /\
        a * b = w /\ (c * w = v \/ c * w = --v) /\
        v IN ring_carrier algebraic_numbers /\
        x = ring_mul (pbeal_cp f) (pbeal_cemb f c)
              (ring_sub (pbeal_cp f) (pbeal_del p f w)
                 (ring_add (pbeal_cp f)
                    (ring_mul (pbeal_cp f) (pbeal_cemb f a) (pbeal_del p f b))
                    (ring_mul (pbeal_cp f) (pbeal_cemb f b)
                                           (pbeal_del p f a))))
        ==> pbeal_cnorm f x <= f v`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN SUBST1_TAC THEN PBEAL_M4_COEFF_SETUP_TAC THEN
  SUBGOAL_THEN
   `w IN ring_carrier algebraic_numbers /\ (f:complex->real) w <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_NUMBERS_CLOSED; PBEAL_M3_PABS_MUL_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pbeal_del p f w IN ring_carrier(pbeal_cp f) /\
    pbeal_del p f a IN ring_carrier(pbeal_cp f) /\
    pbeal_del p f b IN ring_carrier(pbeal_cp f)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC PBEAL_M4_DEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:complex->real) v = f(c * w)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC PBEAL_M4_COEFF_SCALE THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [PBEAL_M4_COEFF_IN_TAC [];
    ASM_SMT_TAC[PBEAL_M4_DEL_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The extension of the coefficient to the nonintegral algebraic numbers.    *)
(* ------------------------------------------------------------------------- *)

let pbeal_m4_coeff_ext = new_definition
 `pbeal_m4_coeff_ext (p:num) (f:complex->real) (t:complex) =
    if f t <= &1 then pbeal_del p f t
    else ring_neg (pbeal_cp f)
           (ring_mul (pbeal_cp f) (pbeal_cemb f (t pow 2))
                     (pbeal_del p f (inv t)))`;;

let PBEAL_M4_COEFF_INV_LE = prove
 (`!p f t. prime p /\ pbeal_pabs p f /\
          t IN ring_carrier algebraic_numbers /\ ~(f t <= &1)
          ==> ~(t = Cx(&0)) /\ inv t IN ring_carrier algebraic_numbers /\
              f(inv t) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PBEAL_M3_PABS_LABEL_TAC THEN
  ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED] THEN ASM_SMT_TAC[REAL_INV_LE_1]);;

let PBEAL_M4_COEFF_EXT = prove
 (`!p f t. prime p /\ pbeal_pabs p f /\
          t IN ring_carrier algebraic_numbers
          ==> pbeal_m4_coeff_ext p f t IN ring_carrier(pbeal_cp f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pbeal_m4_coeff_ext] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC PBEAL_M4_DEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL PBEAL_M4_COEFF_INV_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  PBEAL_M4_COEFF_SETUP_TAC THEN
  ASM_SMT_TAC[RING_NEG; RING_MUL; ALGEBRAIC_NUMBERS_CLOSED; PBEAL_M4_DEL]);;

(* ------------------------------------------------------------------------- *)
(* The identities of the three mixed cases, in a commutative ring. In the    *)
(* applications tt, uu, aa, bb are the images of t, u, 1/t, 1/u (in          *)
(* PBEAL_M4_COEFF_RING_C2 aa is the image of 1/(t u)), t2, u2, pp those of   *)
(* t^2, u^2, (t u)^2, ww that of t u, cc that of u t^2, and d1, d2, d3 are   *)
(* coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_COEFF_RING_B = RING_RULE
 `!r:A ring. !pp aa bb tt uu u2 t2 d1 d2 d3.
     pp IN ring_carrier r /\ aa IN ring_carrier r /\ bb IN ring_carrier r /\
     tt IN ring_carrier r /\ uu IN ring_carrier r /\ u2 IN ring_carrier r /\
     t2 IN ring_carrier r /\ d1 IN ring_carrier r /\ d2 IN ring_carrier r /\
     d3 IN ring_carrier r /\
     ring_mul r pp aa = ring_mul r tt u2 /\
     ring_mul r pp bb = ring_mul r uu t2
     ==> ring_sub r (ring_neg r (ring_mul r pp d1))
           (ring_add r (ring_mul r tt (ring_neg r (ring_mul r u2 d2)))
                       (ring_mul r uu (ring_neg r (ring_mul r t2 d3)))) =
         ring_mul r (ring_neg r pp)
           (ring_sub r d1
              (ring_add r (ring_mul r aa d2) (ring_mul r bb d3)))`;;

let PBEAL_M4_COEFF_RING_C1 = RING_RULE
 `!r:A ring. !tt aa ww uu t2 d1 d2 d3.
     tt IN ring_carrier r /\ aa IN ring_carrier r /\ ww IN ring_carrier r /\
     uu IN ring_carrier r /\ t2 IN ring_carrier r /\
     d1 IN ring_carrier r /\ d2 IN ring_carrier r /\ d3 IN ring_carrier r /\
     ring_mul r tt aa = ring_1 r /\
     ring_mul r tt ww = ring_mul r uu t2
     ==> ring_sub r d1
           (ring_add r (ring_mul r tt d2)
                       (ring_mul r uu (ring_neg r (ring_mul r t2 d3)))) =
         ring_mul r (ring_neg r tt)
           (ring_sub r d2
              (ring_add r (ring_mul r aa d1) (ring_mul r ww d3)))`;;

let PBEAL_M4_COEFF_RING_C2 = RING_RULE
 `!r:A ring. !cc uu t2 aa tt pp d1 d2 d3.
     cc IN ring_carrier r /\ uu IN ring_carrier r /\ t2 IN ring_carrier r /\
     aa IN ring_carrier r /\ tt IN ring_carrier r /\ pp IN ring_carrier r /\
     d1 IN ring_carrier r /\ d2 IN ring_carrier r /\ d3 IN ring_carrier r /\
     ring_mul r uu t2 = cc /\
     ring_mul r cc aa = tt /\
     ring_mul r cc uu = pp
     ==> ring_sub r (ring_neg r (ring_mul r pp d1))
           (ring_add r (ring_mul r tt d2)
                       (ring_mul r uu (ring_neg r (ring_mul r t2 d3)))) =
         ring_mul r cc
           (ring_sub r d3
              (ring_add r (ring_mul r aa d2) (ring_mul r uu d1)))`;;

(* ------------------------------------------------------------------------- *)
(* The product rule for the extension when t is not integral.                *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_COEFF_EXT_MUL_LEMMA = prove
 (`!p f t u.
        prime p /\ pbeal_pabs p f /\
        t IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers /\ ~(f t <= &1)
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f) (pbeal_m4_coeff_ext p f (t * u))
                 (ring_add (pbeal_cp f)
                    (ring_mul (pbeal_cp f) (pbeal_cemb f t)
                                           (pbeal_m4_coeff_ext p f u))
                    (ring_mul (pbeal_cp f) (pbeal_cemb f u)
                                           (pbeal_m4_coeff_ext p f t))))
            <= f(t * u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL PBEAL_M4_COEFF_INV_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  PBEAL_M4_COEFF_SETUP_TAC THEN
  SUBGOAL_THEN `pbeal_del p f (inv t) IN ring_carrier(pbeal_cp f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PBEAL_M4_DEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `t * u IN ring_carrier algebraic_numbers /\
    --t IN ring_carrier algebraic_numbers /\
    inv t * inv u IN ring_carrier algebraic_numbers /\
    u * t pow 2 IN ring_carrier algebraic_numbers /\
    t pow 2 IN ring_carrier algebraic_numbers /\
    u pow 2 IN ring_carrier algebraic_numbers /\
    (t * u) pow 2 IN ring_carrier algebraic_numbers /\
    --((t * u) pow 2) IN ring_carrier algebraic_numbers`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `pbeal_cemb f t IN ring_carrier(pbeal_cp f) /\
    pbeal_cemb f u IN ring_carrier(pbeal_cp f) /\
    pbeal_cemb f (inv t) IN ring_carrier(pbeal_cp f) /\
    pbeal_cemb f (inv u) IN ring_carrier(pbeal_cp f) /\
    pbeal_cemb f (t * u) IN ring_carrier(pbeal_cp f) /\
    pbeal_cemb f (inv(t * u)) IN ring_carrier(pbeal_cp f) /\
    pbeal_cemb f (u * t pow 2) IN ring_carrier(pbeal_cp f) /\
    pbeal_cemb f (t pow 2) IN ring_carrier(pbeal_cp f) /\
    pbeal_cemb f (u pow 2) IN ring_carrier(pbeal_cp f) /\
    pbeal_cemb f ((t * u) pow 2) IN ring_carrier(pbeal_cp f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]; ALL_TAC] THEN
  ASM_CASES_TAC `(f:complex->real) u <= &1` THENL
   [SUBGOAL_THEN `pbeal_del p f u IN ring_carrier(pbeal_cp f)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PBEAL_M4_DEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(f:complex->real)(t * u) <= &1` THENL
     [(* t not integral, u and t u integral: the rule for (1/t, t u) *)
      SUBGOAL_THEN `pbeal_del p f (t * u) IN ring_carrier(pbeal_cp f)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC PBEAL_M4_DEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[pbeal_m4_coeff_ext] THEN
      MATCH_MP_TAC(SPECL
       [`p:num`; `f:complex->real`; `inv t:complex`; `t * u:complex`;
        `--t:complex`; `u:complex`] PBEAL_M4_COEFF_STEP) THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `~(t = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
      CONJ_TAC THENL [DISJ2_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      SUBGOAL_THEN
       `pbeal_cemb f (--t) = ring_neg (pbeal_cp f) (pbeal_cemb f t)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC PBEAL_M4_COEFF_RING_C1 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PBEAL_M4_COEFF_TRANSFER_1 THEN EXISTS_TAC `p:num` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(t = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
        MATCH_MP_TAC PBEAL_M4_COEFF_TRANSFER THEN EXISTS_TAC `p:num` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
      (* t and t u not integral, u integral: the rule for (1/(t u), u) *)
      MP_TAC(SPECL [`p:num`; `f:complex->real`; `t * u:complex`]
        PBEAL_M4_COEFF_INV_LE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[ALGEBRAIC_NUMBERS_CLOSED]; STRIP_TAC] THEN
      SUBGOAL_THEN `~(u = Cx(&0))` ASSUME_TAC THENL
       [UNDISCH_TAC `~(t * u = Cx(&0))` THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN `pbeal_del p f (inv(t * u)) IN ring_carrier(pbeal_cp f)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC PBEAL_M4_DEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[pbeal_m4_coeff_ext] THEN
      MATCH_MP_TAC(SPECL
       [`p:num`; `f:complex->real`; `inv(t * u):complex`; `u:complex`;
        `(u:complex) * t pow 2`; `inv t:complex`] PBEAL_M4_COEFF_STEP) THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`~(t = Cx(&0))`; `~(u = Cx(&0))`] THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [DISJ1_TAC THEN UNDISCH_TAC `~(t = Cx(&0))` THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      MATCH_MP_TAC PBEAL_M4_COEFF_RING_C2 THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      MATCH_MP_TAC PBEAL_M4_COEFF_TRANSFER_2 THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THENL
       [MAP_EVERY UNDISCH_TAC [`~(t = Cx(&0))`; `~(u = Cx(&0))`] THEN
        CONV_TAC COMPLEX_FIELD;
        CONV_TAC COMPLEX_RING]];
    (* t and u not integral: the rule for (1/t, 1/u) *)
    MP_TAC(SPECL [`p:num`; `f:complex->real`; `u:complex`]
      PBEAL_M4_COEFF_INV_LE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((f:complex->real)(t * u) <= &1)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(f:complex->real)(t * u) = f t * f u` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`(f:complex->real) t - &1`; `(f:complex->real) u - &1`]
        REAL_LT_MUL) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `pbeal_del p f (inv u) IN ring_carrier(pbeal_cp f) /\
      pbeal_del p f (inv t * inv u) IN ring_carrier(pbeal_cp f)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC PBEAL_M4_DEL THEN
     ASM_SMT_TAC[PBEAL_M3_PABS_MUL_LE];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[pbeal_m4_coeff_ext; COMPLEX_INV_MUL] THEN
    MATCH_MP_TAC(SPECL
     [`p:num`; `f:complex->real`; `inv t:complex`; `inv u:complex`;
      `--(((t:complex) * u) pow 2)`; `inv t * inv u:complex`]
     PBEAL_M4_COEFF_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISJ2_TAC THEN
      MAP_EVERY UNDISCH_TAC [`~(t = Cx(&0))`; `~(u = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `pbeal_cemb f (--((t * u) pow 2)) =
      ring_neg (pbeal_cp f) (pbeal_cemb f ((t * u) pow 2))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC PBEAL_M4_COEFF_RING_B THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC PBEAL_M4_COEFF_TRANSFER THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC `~(t = Cx(&0))`; UNDISCH_TAC `~(u = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The product rule for the extension, for all algebraic t and u.            *)
(* ------------------------------------------------------------------------- *)

let PBEAL_M4_COEFF_EXT_MUL = prove
 (`!p f t u.
        prime p /\ pbeal_pabs p f /\
        t IN ring_carrier algebraic_numbers /\
        u IN ring_carrier algebraic_numbers
        ==> pbeal_cnorm f
              (ring_sub (pbeal_cp f) (pbeal_m4_coeff_ext p f (t * u))
                 (ring_add (pbeal_cp f)
                    (ring_mul (pbeal_cp f) (pbeal_cemb f t)
                                           (pbeal_m4_coeff_ext p f u))
                    (ring_mul (pbeal_cp f) (pbeal_cemb f u)
                                           (pbeal_m4_coeff_ext p f t))))
            <= f(t * u)`,
  ASM_SMT_TAC[PBEAL_M4_COEFF_EXT_MUL_LEMMA; PBEAL_M3_PABS_MUL_LE;
    pbeal_m4_coeff_ext; PBEAL_M4_DEL_MUL; COMPLEX_MUL_SYM; RING_ADD_SYM;
      PBEAL_M4_COEFF_EMB; RING_MUL; PBEAL_M4_COEFF_EXT]);;
