(* ========================================================================= *)
(* Displacement powers of the base powers. With the base powers              *)
(* X(i,0)^(p^(s-1)), homogeneous of slot weight P = p^(s-1), the             *)
(* displacement powers have Witt degree at most P times the ordinary degree  *)
(* (ABC_SPLIT_DEGREE_DISPLACEMENT); after the shift by a Witt point z and    *)
(* the translation of the ordinary variables by the center (the p^(s-1)-th   *)
(* powers of the base slots of z), they have joint low order P times the     *)
(* degree (ABC_SPLIT_JOINT_LOW_DISPLACEMENT, in characteristic p), so those  *)
(* of degree above 2J vanish on product jets (ABC_SPLIT_RECT_DISPLACEMENT).  *)
(*                                                                           *)
(*   abc_split_p p s                    the slot weight P = p^(s-1)          *)
(*   abc_split_base_pow r p s i         the base power X(i,0)^(p^(s-1))      *)
(*   abc_split_displacement r p s k     the displacement power (U - t)^k of  *)
(*                                      the base powers U                    *)
(*   abc_split_joint_low p s r z c f    f has joint low order c at z         *)
(*   abc_split_center p s r z i         the center: the p^(s-1)-th power of  *)
(*                                      the base slot of z i                 *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_split_core.ml, ABC/abc_split_rect.ml     *)
(* and ABC/abc_witt_defs.ml).                                                *)
(* - abc_split_p p s is the real &p pow (s - 1) (cut-off subtraction).       *)
(* - abc_split_base_pow r p s i is the polynomial                            *)
(*   poly_pow r (poly_var r (i,0)) (p EXP (s - 1))                           *)
(*   of the Witt slot variables; the ring r and the prime p are explicit.    *)
(*   The base slot of z i is z i 0.                                          *)
(* - abc_split_joint_low p s r z c f: for every multi-index m of finite      *)
(*   support, the shift of the coefficient f m by z has low order            *)
(*   c - P times monomial_deg m, in the sense of                             *)
(*   abc_witt_low r (abc_witt_wt p).                                         *)
(* - The hypotheses are ~(s = 0); prime p /\ ~(p = 2) where the Witt ring    *)
(*   is used (the prime 2 is excluded in ABC/abc_witt_vec.ml), prime p alone *)
(*   for ABC_SPLIT_P_POS; ring_char r = p for the characteristic p. The Witt *)
(*   point is z:V->num->A with every z i in the carrier of                   *)
(*   abc_witt_w p s r (a hypothesis); the zero of the mixed polynomials is   *)
(*   poly_0 (abc_witt_wp r s); multi-indices k have finite support.          *)
(* - Proofs: ABC_SPLIT_DEGREE_DISPLACEMENT and                               *)
(*   ABC_SPLIT_JOINT_LOW_DISPLACEMENT by ABC_SPLIT_DISP_INDUCTION;           *)
(*   ABC_SPLIT_SHIFT_BASE_POW by the Frobenius identity FROBENIUS_ADD_POWER  *)
(*   in the polynomial ring (characteristic p). Auxiliary lemmas:            *)
(*   ABC_SPLIT_BASE_POW_WP_LEMMA, _WP_OPS_LEMMA,                             *)
(*   _SHIFT_0_1_LEMMA, _SUB_ADD_LEMMA, _ADD_SUB_CANCEL_LEMMA, _CENTER_LEMMA  *)
(*   (the centers lie in the carrier of r).                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_split_rect.ml";;
needs "ABC/abc_split_taylor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The slot weight of the base powers.                                       *)
(* ------------------------------------------------------------------------- *)

let abc_split_p = new_definition
 `abc_split_p (p:num) (s:num) = &p pow (s - 1)`;;

let ABC_SPLIT_P_NONNEG = prove
 (`!p s. &0 <= abc_split_p p s`,
  SIMP_TAC[abc_split_p; REAL_POW_LE; REAL_POS]);;

let ABC_SPLIT_P_POS = prove
 (`!p s. prime p ==> &0 < abc_split_p p s`,
  ASM_SMT_TAC[abc_split_p; REAL_POW_LT; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Base powers and displacement powers.                                      *)
(* ------------------------------------------------------------------------- *)

let abc_split_base_pow = new_definition
 `abc_split_base_pow (r:A ring) (p:num) (s:num) (i:V) =
    poly_pow r (poly_var r (i,0)) (p EXP (s - 1))`;;

let abc_split_displacement = new_definition
 `abc_split_displacement (r:A ring) (p:num) (s:num) (k:V->num) =
    abc_split_disp r s (abc_split_base_pow r p s) k`;;

let ABC_SPLIT_HOMOG_BASE_POW = prove
 (`!(r:A ring) p s (i:V).
        ~(s = 0)
        ==> abc_witt_homog r (abc_witt_wt p) (abc_split_p p s)
                           (abc_split_base_pow r p s i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_split_base_pow; abc_split_p] THEN
  ASM_SMT_TAC[REAL_OF_NUM_POW; ABC_WITT_HOMOG_POW;
    RING_POLYNOMIAL_VAR; ABC_WITT_HOMOG_X; abc_witt_wt]);;

let ABC_SPLIT_BASE_POW_WP_LEMMA = prove
 (`!(r:A ring) p s (i:V).
        ~(s = 0)
        ==> abc_split_base_pow r p s i IN ring_carrier(abc_witt_wp r s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_split_base_pow; abc_witt_wp;
    GSYM(ISPECL [`r:A ring`; `{v:V#num | SND v < s}`] RING_POW_POLY_RING)] THEN
  ASM_SMT_TAC[RING_POW; POLY_VAR]);;

let ABC_SPLIT_DEGREE_DISPLACEMENT = prove
 (`!(r:A ring) p s (k:V->num).
        ~(s = 0) /\ FINITE(monomial_vars k)
        ==> abc_split_witt_deg r p (abc_split_p p s * &(monomial_deg k))
                               (abc_split_displacement r p s k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_split_displacement] THEN
  MATCH_MP_TAC ABC_SPLIT_DISP_INDUCTION THEN
  ASM_SIMP_TAC[ABC_SPLIT_BASE_POW_WP_LEMMA; ABC_SPLIT_WITT_DEG_ONE;
               ABC_SPLIT_WITT_DEG_MUL] THEN
  X_GEN_TAC `i:V` THEN MATCH_MP_TAC ABC_SPLIT_WITT_DEG_SUB THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_SPLIT_WITT_DEG_C THEN
    ASM_SIMP_TAC[ABC_WITT_HOMOG_DEG; ABC_SPLIT_HOMOG_BASE_POW];
    MATCH_MP_TAC ABC_SPLIT_WITT_DEG_MONO THEN EXISTS_TAC `&0` THEN
    REWRITE_TAC[ABC_SPLIT_WITT_DEG_X; ABC_SPLIT_P_NONNEG]]);;

(* ------------------------------------------------------------------------- *)
(* Joint lower bounds.                                                       *)
(* ------------------------------------------------------------------------- *)

let abc_split_joint_low = new_definition
 `abc_split_joint_low (p:num) (s:num) (r:A ring) (z:V->num->A) (c:real)
                      (f:(V->num)->(V#num->num)->A) <=>
    !m. FINITE(monomial_vars m)
        ==> abc_witt_low r (abc_witt_wt p)
              (c - abc_split_p p s * &(monomial_deg m))
              (abc_witt_shift p s r z (f m))`;;

let ABC_SPLIT_WP_OPS_LEMMA = prove
 (`!(r:A ring) s.
        ring_0(abc_witt_wp r s) = (poly_0 r:(V#num->num)->A) /\
        ring_1(abc_witt_wp r s) = (poly_1 r:(V#num->num)->A) /\
        ring_sub(abc_witt_wp r s) = (poly_sub r:((V#num->num)->A)->
                                     ((V#num->num)->A)->(V#num->num)->A) /\
        ring_mul(abc_witt_wp r s) = (poly_mul r:((V#num->num)->A)->
                                     ((V#num->num)->A)->(V#num->num)->A)`,
  REWRITE_TAC[abc_witt_wp; POLY_RING_CLAUSES]);;

let ABC_SPLIT_JOINT_LOW_SUB = prove
 (`!p s (r:A ring) (z:V->num->A) c f g.
        prime p /\ ~(p = 2) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        abc_split_joint_low p s r z c f /\ abc_split_joint_low p s r z c g
        ==> abc_split_joint_low p s r z c (poly_sub (abc_witt_wp r s) f g)`,
  REWRITE_TAC[abc_split_joint_low] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[poly_sub] THEN
  MP_TAC(SPEC_ALL ABC_WITT_RING_HOMOMORPHISM_SHIFT) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; ABC_SPLIT_RECT_COEFF_LEMMA;
    ABC_SPLIT_WP_OPS_LEMMA; ABC_WITT_LOW_SUB]);;

let ABC_SPLIT_JOINT_LOW_MUL = prove
 (`!p s (r:A ring) (z:V->num->A) c c' f g.
        prime p /\ ~(p = 2) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        g IN ring_carrier(abc_split_mixed r s) /\
        abc_split_joint_low p s r z c f /\ abc_split_joint_low p s r z c' g
        ==> abc_split_joint_low p s r z (c + c')
              (poly_mul (abc_witt_wp r s) f g)`,
  REWRITE_TAC[abc_split_joint_low] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[poly_mul] THEN
  MP_TAC(SPEC_ALL ABC_WITT_RING_HOMOMORPHISM_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      rand o snd)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORPAIRS; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[RING_MUL; ABC_SPLIT_RECT_COEFF_LEMMA];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[abc_witt_wp] THEN
  MATCH_MP_TAC ABC_WITT_LOW_SUM THEN
  ASM_REWRITE_TAC[MONOMIAL_FINITE_DIVISORPAIRS; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`k:V->num`; `l:V->num`] THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; GSYM abc_witt_wp] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    ABC_SPLIT_RECT_COEFF_LEMMA]) THEN
  ASM_SIMP_TAC[RING_MUL; ABC_WITT_SHIFT_WP; ABC_SPLIT_RECT_COEFF_LEMMA] THEN
  MP_TAC(ISPECL [`k:V->num`; `l:V->num`; `m:V->num`]
                ABC_SPLIT_RECT_DIVISORPAIR_LEMMA) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[ABC_SPLIT_WP_OPS_LEMMA; GSYM REAL_OF_NUM_ADD;
    REAL_ARITH `(c + c') - P * (a + b) = (c - P * a) + (c' - P * b)`] THEN
  ASM_SMT_TAC[ABC_WITT_LOW_MUL; ABC_WITT_WP_RING_POLYNOMIAL;
    ABC_WITT_SHIFT_WP; ABC_SPLIT_RECT_COEFF_LEMMA]);;

let ABC_SPLIT_SHIFT_0_1_LEMMA = prove
 (`!p s (r:A ring) (z:V->num->A).
        prime p /\ ~(p = 2) /\ (!j. z j IN ring_carrier(abc_witt_w p s r))
        ==> abc_witt_shift p s r z (poly_0 r) = poly_0 r /\
            abc_witt_shift p s r z (poly_1 r) = poly_1 r`,
  ASM_SMT_TAC[poly_0; poly_1; ABC_WITT_SHIFT_C; RING_0; RING_1]);;

let ABC_SPLIT_JOINT_LOW_C = prove
 (`!p s (r:A ring) (z:V->num->A) c a.
        prime p /\ ~(p = 2) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r)) /\
        a IN ring_carrier(abc_witt_wp r s) /\
        abc_witt_low r (abc_witt_wt p) c (abc_witt_shift p s r z a)
        ==> abc_split_joint_low p s r z c (poly_const (abc_witt_wp r s) a)`,
  ASM_SMT_TAC[abc_split_joint_low; poly_const; MONOMIAL_DEG_1;
    ABC_SPLIT_WP_OPS_LEMMA; ABC_SPLIT_SHIFT_0_1_LEMMA;
    ABC_WITT_LOW_ZERO]);;

let ABC_SPLIT_JOINT_LOW_ONE = prove
 (`!p s (r:A ring) (z:V->num->A).
        prime p /\ ~(p = 2) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r))
        ==> abc_split_joint_low p s r z (&0) (poly_1 (abc_witt_wp r s))`,
  ASM_SMT_TAC[poly_1; ABC_SPLIT_JOINT_LOW_C; RING_1; ABC_SPLIT_WP_OPS_LEMMA;
    ABC_SPLIT_SHIFT_0_1_LEMMA; ABC_WITT_LOW_ONE]);;

let ABC_SPLIT_JOINT_LOW_X = prove
 (`!p s (r:A ring) (z:V->num->A) i.
        prime p /\ ~(p = 2) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r))
        ==> abc_split_joint_low p s r z (abc_split_p p s)
              (poly_var (abc_witt_wp r s) i)`,
  ASM_SMT_TAC[abc_split_joint_low; poly_var; ABC_SPLIT_WP_OPS_LEMMA;
    ABC_SPLIT_SHIFT_0_1_LEMMA; ABC_WITT_LOW_ZERO; MONOMIAL_DEG_VAR;
    ABC_WITT_LOW_ONE]);;

let ABC_SPLIT_JOINT_LOW_RECT = prove
 (`!p s (r:A ring) (z:V->num->A) c f d J.
        prime p /\ ~(p = 2) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r)) /\
        f IN ring_carrier(abc_split_mixed r s) /\
        abc_split_joint_low p s r z c f /\ d + abc_split_p p s * &J < c
        ==> abc_split_rect p s r z d J f (poly_0 (abc_witt_wp r s))`,
  REWRITE_TAC[abc_split_joint_low; abc_split_rect; abc_witt_jet] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_sub r ((f:(V->num)->(V#num->num)->A) m)
               (poly_0 (abc_witt_wp r s) m) = f m`
  SUBST1_TAC THENL
   [REWRITE_TAC[poly_0; poly_const; COND_ID; ABC_SPLIT_WP_OPS_LEMMA;
      FUN_EQ_THM; poly_sub] THEN
    ASM_SMT_TAC[RING_SUB_RZERO; POLY_MONOMIAL_IN_CARRIER; abc_witt_wp;
      ABC_SPLIT_RECT_COEFF_LEMMA];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_LOW_HIGH THEN
  EXISTS_TAC `c - abc_split_p p s * &(monomial_deg(m:V->num))` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`abc_split_p p s`; `&(monomial_deg(m:V->num))`; `&J:real`]
                REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; ABC_SPLIT_P_NONNEG] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The center of a Witt point and the displacement after translation.        *)
(* ------------------------------------------------------------------------- *)

let abc_split_center = new_definition
 `abc_split_center (p:num) (s:num) (r:A ring) (z:V->num->A) (i:V) =
    ring_pow r (z i 0) (p EXP (s - 1))`;;

let ABC_SPLIT_SHIFT_BASE_POW = prove
 (`!p s (r:A ring) (z:V->num->A) i.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r))
        ==> abc_witt_shift p s r z (abc_split_base_pow r p s i) =
            poly_add r (poly_const r (abc_split_center p s r z i))
                       (abc_split_base_pow r p s i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_split_base_pow; abc_split_center] THEN
  SUBGOAL_THEN
   `poly_var r (i:V,0) IN ring_carrier(abc_witt_wp (r:A ring) s)`
  ASSUME_TAC THENL
   [REWRITE_TAC[abc_witt_wp; POLY_VAR; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_WITT_RING_HOMOMORPHISM_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`poly_var r (i:V,0):(V#num->num)->A`;
                             `p EXP (s - 1)`] o
             MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[abc_witt_wp; RING_POW_POLY_RING] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ABC_WITT_SHIFT_X] THEN
  SUBGOAL_THEN
   `((poly_const r:A->(V#num->num)->A) o (z:V->num->A) i) IN
    ring_carrier(abc_witt_w p s (poly_ring r (:V#num)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_CARRIER; o_THM; POLY_CONST;
     POLY_RING_CLAUSES;
     poly_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (:V#num)`]
                ABC_WITT_W_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`(poly_const r:A->(V#num->num)->A) o
                              (z:V->num->A) i`;
                             `abc_witt_wx (r:A ring) s (i:V)`] o
             MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  ASM_SIMP_TAC[ABC_WITT_WX_IN_CARRIER; o_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[abc_witt_wx; POLY_RING_CLAUSES;
    ARITH_RULE `~(s = 0) ==> 0 < s`] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:V#num)`; `s - 1`;
                 `poly_const r ((z:V->num->A) i 0):(V#num->num)->A`;
                 `poly_var r (i:V,0):(V#num->num)->A`]
                FROBENIUS_ADD_POWER) THEN
  ASM_SMT_TAC[RING_CHAR_POLY_RING; POLY_CONST; POLY_VAR;
    ABC_WITT_W_SLOT_IN_CARRIER; POLY_RING_CLAUSES;
    RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_POW]);;

let ABC_SPLIT_SUB_ADD_LEMMA = prove
 (`!(R:B ring) a b x.
        a IN ring_carrier R /\ b IN ring_carrier R /\ x IN ring_carrier R
        ==> ring_sub R a (ring_add R b x) = ring_sub R (ring_sub R a b) x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let ABC_SPLIT_ADD_SUB_CANCEL_LEMMA = prove
 (`!(R:B ring) a b.
        a IN ring_carrier R /\ b IN ring_carrier R
        ==> ring_sub R (ring_add R a b) a = b`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let ABC_SPLIT_CENTER_LEMMA = prove
 (`!p s (r:A ring) (z:V->num->A).
        prime p /\ ~(p = 2) /\ (!j. z j IN ring_carrier(abc_witt_w p s r))
        ==> !j. abc_split_center p s r z j IN ring_carrier r`,
  ASM_SMT_TAC[abc_split_center; RING_POW; ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_SPLIT_JOINT_LOW_ATOM = prove
 (`!p s (r:A ring) (z:V->num->A) i.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r))
        ==> abc_split_joint_low p s r z (abc_split_p p s)
              (abc_split_ord_shift r s (abc_split_center p s r z)
                 (poly_sub (abc_witt_wp r s)
                    (poly_const (abc_witt_wp r s) (abc_split_base_pow r p s i))
                    (poly_var (abc_witt_wp r s) i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j:V. abc_split_center p s r z j IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABC_SPLIT_CENTER_LEMMA]; ALL_TAC] THEN
  ABBREV_TAC `B = abc_split_base_pow (r:A ring) p s (i:V)` THEN
  ABBREV_TAC `Z = poly_const r (abc_split_center p s r z (i:V)):
                    (V#num->num)->A` THEN
  SUBGOAL_THEN
   `(B:(V#num->num)->A) IN ring_carrier(abc_witt_wp (r:A ring) s) /\
    (Z:(V#num->num)->A) IN ring_carrier(abc_witt_wp (r:A ring) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_SPLIT_BASE_POW_WP_LEMMA; abc_witt_wp; POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_sub r (B:(V#num->num)->A) Z IN
    ring_carrier(abc_witt_wp (r:A ring) s) /\
    poly_const (abc_witt_wp r s) (B:(V#num->num)->A) IN
    ring_carrier(abc_split_mixed (r:A ring) s) /\
    poly_const (abc_witt_wp r s) (Z:(V#num->num)->A) IN
    ring_carrier(abc_split_mixed (r:A ring) s) /\
    poly_var (abc_witt_wp r s) (i:V) IN
    ring_carrier(abc_split_mixed (r:A ring) s:
                 ((V->num)->(V#num->num)->A)ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[abc_split_mixed; POLY_CONST; POLY_VAR; IN_UNIV] THEN
    ASM_SMT_TAC[RING_SUB; ABC_SPLIT_WP_OPS_LEMMA];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:num`; `abc_split_center p s r (z:V->num->A)`]
                ABC_SPLIT_ORD_SHIFT_HOM_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_SUB
   (ISPECL [`abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`; `(:V)`]
           RING_HOMOMORPHISM_POLY_CONST)) THEN
  MP_TAC(ISPEC `abc_split_mixed (r:A ring) s:((V->num)->(V#num->num)->A)ring`
               ABC_SPLIT_SUB_ADD_LEMMA) THEN
  REWRITE_TAC[abc_split_mixed; TR_MV_HASSE_POLY_RING_OPS;
              ABC_SPLIT_WP_OPS_LEMMA] THEN
  REWRITE_TAC[GSYM abc_split_mixed] THEN
  DISCH_THEN(fun sa -> DISCH_THEN(fun hc -> DISCH_THEN(fun hs ->
    ASM_SIMP_TAC[hs; sa; GSYM hc; ABC_SPLIT_ORD_SHIFT_C;
                 ABC_SPLIT_ORD_SHIFT_X]))) THEN
  MATCH_MP_TAC ABC_SPLIT_JOINT_LOW_SUB THEN
  ASM_SIMP_TAC[ABC_SPLIT_JOINT_LOW_X; abc_split_mixed; POLY_CONST] THEN
  MATCH_MP_TAC ABC_SPLIT_JOINT_LOW_C THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL ABC_WITT_RING_HOMOMORPHISM_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`B:(V#num->num)->A`; `Z:(V#num->num)->A`] o
             MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[ABC_SPLIT_WP_OPS_LEMMA] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL ABC_SPLIT_SHIFT_BASE_POW) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `z:V->num->A`;
                 `abc_split_center p s r (z:V->num->A) (i:V)`]
                ABC_WITT_SHIFT_C) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`abc_witt_wp (r:A ring) s:((V#num->num)->A)ring`;
                 `Z:(V#num->num)->A`; `B:(V#num->num)->A`]
                ABC_SPLIT_ADD_SUB_CANCEL_LEMMA) THEN
  ASM_REWRITE_TAC[abc_witt_wp; TR_MV_HASSE_POLY_RING_OPS] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[ABC_WITT_HOMOG_LOW;
    ABC_SPLIT_HOMOG_BASE_POW]);;

let ABC_SPLIT_JOINT_LOW_DISPLACEMENT = prove
 (`!p s (r:A ring) (z:V->num->A) k.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r)) /\
        FINITE(monomial_vars k)
        ==> abc_split_joint_low p s r z (abc_split_p p s * &(monomial_deg k))
              (abc_split_ord_shift r s (abc_split_center p s r z)
                 (abc_split_displacement r p s k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_split_displacement] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:num`;
    `abc_split_base_pow (r:A ring) p s:V->(V#num->num)->A`;
    `abc_split_p p s`;
    `\c (f:(V->num)->(V#num->num)->A).
       abc_split_joint_low p s r (z:V->num->A) c
         (abc_split_ord_shift r s (abc_split_center p s r z) f)`;
    `k:V->num`] ABC_SPLIT_DISP_INDUCTION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:num`; `abc_split_center p s r (z:V->num->A)`]
                ABC_SPLIT_ORD_SHIFT_HOM_LEMMA) THEN
  ASM_SIMP_TAC[ABC_SPLIT_CENTER_LEMMA; ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE; abc_split_mixed; TR_MV_HASSE_POLY_RING_OPS;
    ABC_SPLIT_BASE_POW_WP_LEMMA; ABC_SPLIT_JOINT_LOW_ATOM;
    ABC_SPLIT_JOINT_LOW_ONE; ABC_SPLIT_JOINT_LOW_MUL]);;

let ABC_SPLIT_RECT_DISPLACEMENT = prove
 (`!p s (r:A ring) (z:V->num->A) d J k.
        prime p /\ ~(p = 2) /\ ring_char r = p /\ ~(s = 0) /\
        (!j. z j IN ring_carrier(abc_witt_w p s r)) /\
        FINITE(monomial_vars k) /\
        d < abc_split_p p s * (&J + &1) /\ 2 * J < monomial_deg k
        ==> abc_split_rect p s r z d J
              (abc_split_ord_shift r s (abc_split_center p s r z)
                 (abc_split_displacement r p s k))
              (poly_0 (abc_witt_wp r s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_SPLIT_JOINT_LOW_RECT THEN
  EXISTS_TAC `abc_split_p p s * &(monomial_deg(k:V->num))` THEN
  ASM_SIMP_TAC[ABC_SPLIT_JOINT_LOW_DISPLACEMENT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:num`; `abc_split_center p s r (z:V->num->A)`]
                  ABC_SPLIT_ORD_SHIFT_HOM_LEMMA) THEN
    ASM_SIMP_TAC[ABC_SPLIT_CENTER_LEMMA; ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE; abc_split_displacement; abc_split_disp; RING_PRODUCT];
    MP_TAC(ISPECL [`abc_split_p p s`; `&(J + 1 + J):real`;
                   `&(monomial_deg(k:V->num)):real`] REAL_LE_LMUL) THEN
    REWRITE_TAC[ABC_SPLIT_P_NONNEG; REAL_OF_NUM_LE] THEN
    ASM_SMT_TAC[]]);;
