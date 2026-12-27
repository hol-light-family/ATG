(* ========================================================================= *)
(* Comparing the three representatives at the label points: the common       *)
(* polynomial evaluated at an integer point is the auxiliary polynomial at   *)
(* the values of the first two entries                                       *)
(* (ABC_RATIONAL_REPRESENTATIVES_COMMON_EVAL); and, by the stability lemma   *)
(* and given the increment estimate at the point, the jet of the common      *)
(* polynomial agrees with that of the factors to the quota times the         *)
(* representative in each direction (ABC_RATIONAL_REPRESENTATIVES_JET_REP):  *)
(* the powers can be extracted since the jet is short, and by Frobenius      *)
(* they take the desired form.                                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_rational_representatives.ml, with abc_witt_jet,           *)
(*   abc_witt_w_low and abc_witt_shift of ABC/abc_witt_defs.ml (the image    *)
(*   of a Witt vector x under a map f is f o x),                             *)
(*   abc_vanishing_target_good of ABC/abc_vanishing_statement.ml,            *)
(*   abc_rational_eval_u of ABC/abc_rational_residual_condition.ml and       *)
(*   abc_rational_quota of ABC/abc_rational_form.ml.                         *)
(* - The stability lemma is no hypothesis of                                 *)
(*   ABC_RATIONAL_REPRESENTATIVES_JET_REP: it is used at the ring            *)
(*   integer_mod_ring p and the variable type (num)abc_residual_var#num of   *)
(*   the formal expansion over the indices i < E inside                      *)
(*   ABC_RESIDUAL_EXTRACT of ABC/abc_residual_extract.ml, whose proof cites  *)
(*   the theorem ABC_VANISHING_STABILITY (through                            *)
(*   ABC_RESIDUAL_LOW_PENALIZED_LEMMA).                                      *)
(* - The point z of ABC_RATIONAL_REPRESENTATIVES_JET_REP is z:V->num->int    *)
(*   with values in the Witt ring on vs; the form is valid over vs; f is in  *)
(*   poly_ring (integer_mod_ring p) (abc_count_slot s).                      *)
(* - The prime is odd, prime p /\ ~(p = 2), as for all the Witt rings        *)
(*   (ABC/abc_witt_vec.ml); the length s is not zero, ~(s = 0).              *)
(* - Internal lemmas ABC_RATIONAL_AGREEMENT_... (among them                  *)
(*   ABC_RATIONAL_AGREEMENT_POWERS_LE, _BASE_DW_POW and _ADAPTED_EQ). Since  *)
(*   z is a Witt vector only on vs, ABC_RATIONAL_REPRESENTATIVES_JET_REP     *)
(*   applies ABC_RESIDUAL_JET_SUBSTITUTE to z modified to 0 outside vs and   *)
(*   transfers the jet back (ABC_RATIONAL_AGREEMENT_SHIFT_EQ,                *)
(*   _JET_TRANSFER).                                                         *)
(* - Variables: the form and the parameter T are Fm and Td (F and T are HOL  *)
(*   constants).                                                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_count_pull.ml";;
needs "ABC/abc_rational_representatives.ml";;
needs "ABC/abc_residual_extract.ml";;
needs "ABC/abc_residual_substitute.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_RATIONAL_AGREEMENT_POLY_UNIV = prove
 (`!(vs:V->bool) p.
        p IN ring_carrier(poly_ring integer_ring vs)
        ==> p IN ring_carrier(poly_ring integer_ring (:V))`,
  MATCH_ACCEPT_TAC ABC_RATIONAL_PROBES_POLY_UNIV);;

let ABC_RATIONAL_AGREEMENT_WAEVAL_EQ = prove
 (`!(r:A ring) (a:B ring) (S:V#num->bool) h k (x:V->num->B) y f.
        (!c. c IN ring_carrier r ==> h c = k c) /\
        (!v. v IN S ==> x (FST v) (SND v) = y (FST v) (SND v) /\
                        y (FST v) (SND v) IN ring_carrier a) /\
        f IN ring_carrier(poly_ring r S)
        ==> abc_witt_waeval (r,a) h x f = abc_witt_waeval (r,a) k y f`,
  ASM_SMT_TAC[abc_witt_waeval; POLY_EXTEND_EQ]);;

let ABC_RATIONAL_AGREEMENT_DW_HOM = prove
 (`!p s. prime p /\ ~(p = 2)
         ==> ring_homomorphism(poly_ring integer_ring (:V),
                 abc_witt_w p s (poly_ring (integer_mod_ring p) (:V#num)))
               (abc_rational_representatives_digit_w p s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `abc_rational_representatives_digit_w p s:((V->num)->int)->num->(V#num->num)->int =
    abc_witt_expand_w p s (integer_mod_ring p) o
    (\g. ring_of_int (abc_witt_w p s (integer_mod_ring p)) o g)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; abc_rational_representatives_digit_w];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_EXPAND_W; RING_HOMOMORPHISM_POLY_RINGS;
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT]]);;

let ABC_RATIONAL_AGREEMENT_DW_EVAL = prove
 (`!p s (z:V->int) g.
        prime p /\ ~(p = 2) /\ g IN ring_carrier(poly_ring integer_ring (:V))
        ==> abc_witt_waeval (integer_mod_ring p,integer_mod_ring p) I
              (\i. ring_of_int (abc_witt_w p s (integer_mod_ring p)) (z i)) o
            abc_rational_representatives_digit_w p s g =
            ring_of_int (abc_witt_w p s (integer_mod_ring p))
              (poly_evaluate integer_ring g z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_representatives_digit_w] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `integer_mod_ring p`;
                 `\i:V. ring_of_int (abc_witt_w p s (integer_mod_ring p)) (z i)`;
                 `ring_of_int (abc_witt_w p s (integer_mod_ring p)) o
                  (g:(V->num)->int)`]
    ABC_WITT_MAP_WAEVAL_EXPAND_W_SELF) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[IN_RING_POLYNOMIAL_CARRIER_COMPOSE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `abc_witt_w p s (integer_mod_ring p)`; `z:V->int`;
                 `ring_of_int (abc_witt_w p s (integer_mod_ring p))`; `(:V)`;
                 `g:(V->num)->int`] POLY_EVALUATE_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; SUBSET_UNIV;
    poly_evaluate; o_DEF]);;

let ABC_RATIONAL_REPRESENTATIVES_COMMON_EVAL = prove
 (`!p s (vs:V->bool) E Fm f (z:V->int).
        prime p /\ ~(p = 2) /\ abc_rational_form vs E Fm /\
        f IN ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s))
        ==> abc_witt_waeval (integer_mod_ring p,integer_mod_ring p) I
              (\i. ring_of_int (abc_witt_w p s (integer_mod_ring p)) (z i))
              (abc_rational_representatives_common p s E Fm f) =
            abc_witt_waeval (integer_mod_ring p,integer_mod_ring p) I
              (abc_count_vec2
                 (ring_of_int (abc_witt_w p s (integer_mod_ring p))
                    (poly_evaluate integer_ring (abc_rational_form_a E Fm 0) z))
                 (ring_of_int (abc_witt_w p s (integer_mod_ring p))
                    (poly_evaluate integer_ring (abc_rational_form_a E Fm 1) z)))
              f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_representatives_common] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`] ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i j. ring_of_int (abc_witt_w p s (integer_mod_ring p)) i j IN
          ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_W_CARRIER; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_rational_form_a E (Fm:(V)abc_rational_form) 0 IN
      ring_carrier(poly_ring integer_ring (:V)) /\
    abc_rational_form_a E (Fm:(V)abc_rational_form) 1 IN
      ring_carrier(poly_ring integer_ring (:V))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABC_RATIONAL_AGREEMENT_POLY_UNIV THEN
    EXISTS_TAC `vs:V->bool` THEN
    MATCH_MP_TAC ABC_RATIONAL_REPRESENTATIVES_A_IN THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPECL
   [`integer_mod_ring p`; `poly_ring (integer_mod_ring p) (:V#num)`;
    `integer_mod_ring p`] (INST_TYPE [`:num`,`:V`] ABC_WITT_ALG_HOM_WAEVAL)) o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ABC_WITT_RING_HOMOMORPHISM_WAEVAL; RING_HOMOMORPHISM_I];
      ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL];
      REWRITE_TAC[abc_count_vec2] THEN ASM_SMT_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC ABC_RATIONAL_AGREEMENT_WAEVAL_EQ THEN
  EXISTS_TAC `abc_count_slot s` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[o_THM; ABC_WITT_WAEVAL_C; RING_HOMOMORPHISM_I];
    REWRITE_TAC[abc_count_vec2] THEN X_GEN_TAC `v:num#num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[ABC_RATIONAL_AGREEMENT_DW_EVAL]]);;

let ABC_RATIONAL_AGREEMENT_POWERS_LE = prove
 (`!p s (eps:real) (rho:real) Td i.
        &s * rho <= eps / &2
        ==> &(abc_rational_representatives_powers p s eps Td i) <=
            max (&0)
             (((&(abc_rational_pow_idx i) - &1) / &2 -
               &3 / &2 * eps * &(abc_rational_pow_idx i)) *
              (&Td * &p pow (s - 1)) -
              (&(abc_rational_pow_idx i) * &s) *
              (rho * (&Td * &p pow (s - 1))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_rational_representatives_powers; abc_rational_quota] THEN
  ABBREV_TAC `e = abc_rational_pow_idx i` THEN
  ABBREV_TAC `y = &Td * ((&e - &1) / &2 - &2 * eps * &e)` THEN
  ASM_CASES_TAC `&0 <= y` THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= max (&0) b`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    TRANS_TAC REAL_LE_TRANS `&p pow (s - 1) * y` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LMUL; REAL_POW_LE; REAL_POS; ABC_NAT_FLOOR_LE];
      SUBGOAL_THEN
       `&0 <= (&Td * &p pow (s - 1) * &e) * (eps / &2 - &s * rho)`
      MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE];
        EXPAND_TAC "y" THEN REAL_ARITH_TAC]];
    SUBGOAL_THEN `abc_nat_floor y = 0` SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `(n:num) = 0 <=> ~(1 <= n)`; ABC_NAT_LE_FLOOR;
                  ARITH] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[MULT_CLAUSES] THEN REAL_ARITH_TAC]]);;

let ABC_RATIONAL_AGREEMENT_BASE_DW = prove
 (`!p s (g:(V->num)->int).
        prime p /\ ~(p = 2) /\ ~(s = 0) /\
        g IN ring_carrier(poly_ring integer_ring (:V))
        ==> abc_rational_representatives_digit_w p s g 0 =
            poly_extend (integer_ring,abc_witt_wp (integer_mod_ring p) s)
              (ring_of_int (abc_witt_wp (integer_mod_ring p) s))
              (\j:V. poly_var (integer_mod_ring p) (j,0)) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `abc_witt_wp (integer_mod_ring p) s:((V#num->num)->int)ring`;
                 `poly_ring (integer_mod_ring p) (:V#num)`;
                 `ring_of_int (abc_witt_wp (integer_mod_ring p) s:((V#num->num)->int)ring)`;
                 `(:V)`; `\j:V. poly_var (integer_mod_ring p) (j,0)`;
                 `I:((V#num->num)->int)->((V#num->num)->int)`;
                 `g:(V->num)->int`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; SUBSET; FORALL_IN_IMAGE; IN_UNIV;
    abc_witt_wp; POLY_VAR] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[POLY_RING_HOMOMORPHISM_I];
    REWRITE_TAC[I_THM; I_O_ID] THEN
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[abc_rational_representatives_digit_w] THEN
  SUBGOAL_THEN
   `ring_of_int (abc_witt_w p s (integer_mod_ring p)) o g IN
    ring_carrier(poly_ring (abc_witt_w p s (integer_mod_ring p)) (:V))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_POLYNOMIAL_CARRIER_COMPOSE; RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_WITT_BASE_EXPAND_W] THEN
  SUBGOAL_THEN
   `(\a:num->int. a 0) o ring_of_int (abc_witt_w p s (integer_mod_ring p)) o g =
    ring_of_int (integer_mod_ring p) o (g:(V->num)->int)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    ASM_SMT_TAC[ABC_WITT_W_BASE; RING_HOMOMORPHISM_RING_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[tr_mv_polynomial_rename] THEN
  MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring p`;
                 `poly_ring (integer_mod_ring p) (:V#num)`;
                 `ring_of_int (integer_mod_ring p)`;
                 `poly_const (integer_mod_ring p):int->(V#num->num)->int`;
                 `\j:V. poly_var (integer_mod_ring p) (j,0)`;
                 `g:(V->num)->int`] POLY_EXTEND_COMPOSE_COEFFS) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
              RING_HOMOMORPHISM_POLY_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; RING_HOMOMORPHISM_RING_OF_INT;
    RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_RATIONAL_AGREEMENT_BASE_DW_POW = prove
 (`!p s (g:(V->num)->int).
        prime p /\ ~(p = 2) /\ ~(s = 0) /\
        g IN ring_carrier(poly_ring integer_ring (:V))
        ==> abc_rational_representatives_digit_w p s g 0 IN
              ring_carrier(abc_witt_wp (integer_mod_ring p) s) /\
            ring_pow (abc_witt_wp (integer_mod_ring p) s)
              (abc_rational_representatives_digit_w p s g 0) (p EXP (s - 1)) =
            abc_rational_eval_u p s g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABC_RATIONAL_AGREEMENT_BASE_DW; POLY_EXTEND; abc_rational_eval_u] THEN
  SUBGOAL_THEN
   `ring_homomorphism(abc_witt_wp (integer_mod_ring p) s,
                      abc_witt_wp (integer_mod_ring p) s)
      (\x:(V#num->num)->int.
          ring_pow (abc_witt_wp (integer_mod_ring p) s) x (p EXP (s - 1)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`abc_witt_wp (integer_mod_ring p) s:((V#num->num)->int)ring`;
                   `s - 1`] RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
    ASM_SIMP_TAC[ring_endomorphism; abc_witt_wp; RING_CHAR_POLY_RING; INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `abc_witt_wp (integer_mod_ring p) s:((V#num->num)->int)ring`;
                 `abc_witt_wp (integer_mod_ring p) s:((V#num->num)->int)ring`;
                 `ring_of_int (abc_witt_wp (integer_mod_ring p) s:
                                 ((V#num->num)->int)ring)`;
                 `(:V)`; `\j:V. poly_var (integer_mod_ring p) (j,0)`;
                 `\x:(V#num->num)->int.
                     ring_pow (abc_witt_wp (integer_mod_ring p) s) x (p EXP (s - 1))`;
                 `g:(V->num)->int`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; SUBSET; FORALL_IN_IMAGE; IN_UNIV;
      abc_witt_wp] THEN
    X_GEN_TAC `j:V` THEN REWRITE_TAC[POLY_VAR; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o CONV_RULE(LAND_CONV BETA_CONV))] THEN
  SUBGOAL_THEN
   `(\x:(V#num->num)->int.
        ring_pow (abc_witt_wp (integer_mod_ring p) s) x (p EXP (s - 1))) o
    ring_of_int (abc_witt_wp (integer_mod_ring p) s) =
    ring_of_int (abc_witt_wp (integer_mod_ring p) s)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; o_THM; RING_HOMOMORPHISM_RING_OF_INT];
    REWRITE_TAC[o_DEF]]);;

let ABC_RATIONAL_AGREEMENT_ADAPTED_EQ = prove
 (`!p s (vs:V->bool) E Fm f l.
        prime p /\ ~(p = 2) /\ abc_rational_form vs E Fm /\ l < 3 /\
        f IN ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s))
        ==> abc_witt_waeval
              (integer_mod_ring p,poly_ring (integer_mod_ring p) (:V#num))
              (poly_const (integer_mod_ring p))
              (abc_count_vec2
                 (ring_add (abc_witt_w p s (poly_ring (integer_mod_ring p) (:V#num)))
                    (ring_product
                       (abc_witt_w p s (poly_ring (integer_mod_ring p) (:V#num)))
                       {i | i < E}
                       (\i. ring_pow
                              (abc_witt_w p s
                                 (poly_ring (integer_mod_ring p) (:V#num)))
                              (abc_rational_representatives_digit_w p s
                                 (abc_rational_form_g Fm l i))
                              (abc_rational_pow_idx i)))
                    (abc_rational_representatives_digit_w p s
                       (abc_rational_discrepancy (poly_ring integer_ring (:V))
                          (abc_rational_form_a E Fm) l)))
                 (abc_rational_representatives_digit_w p s
                    (abc_rational_form_a E Fm (abc_rational_complement_coord l))))
              (abc_count_pull p s (integer_mod_ring p)
                 (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p)) l) f) =
            abc_rational_representatives_common p s E Fm f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!m. m < 3 ==> abc_rational_form_a E (Fm:(V)abc_rational_form) m IN
                   ring_carrier(poly_ring integer_ring (:V))) /\
    (!i. i < E ==> abc_rational_form_g Fm l i IN
                   ring_carrier(poly_ring integer_ring (:V)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABC_RATIONAL_AGREEMENT_POLY_UNIV; ABC_RATIONAL_REPRESENTATIVES_A_IN;
                  abc_rational_form];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `s:num`] ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_AGREEMENT_DW_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASM_SIMP_TAC[GSYM(MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_PRODUCT_POW) th); FINITE_NUMSEG_LT; IN_ELIM_THM;
      GSYM abc_rational_form_a]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_COUNT_WAEVAL_PULL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_RATIONAL_FROM_DIR_IN;
      abc_count_vec2] THEN ASM_SMT_TAC[RING_ADD;
      abc_rational_representatives_digit_w; ABC_WITT_EXPAND_W_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[abc_rational_representatives_common] THEN
  MATCH_MP_TAC ABC_RATIONAL_AGREEMENT_WAEVAL_EQ THEN
  EXISTS_TAC `abc_count_slot s` THEN ASM_REWRITE_TAC[FORALL_PAIR_THM; abc_count_slot;
    IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`abc_witt_w p s (integer_mod_ring p)`;
                 `poly_ring integer_ring (:V)`;
                 `abc_witt_w p s (poly_ring (integer_mod_ring p) (:V#num))`;
                 `\y:num->int. (poly_const (integer_mod_ring p):int->(V#num->num)->int) o y`;
                 `abc_rational_representatives_digit_w p s:
                    ((V->num)->int)->num->(V#num->num)->int`;
                 `abc_rational_form_a E (Fm:(V)abc_rational_form)`; `l:num`; `i:num`]
    ABC_RATIONAL_FROM_DIR_CORRECTED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_WITT_W_MAP; RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[abc_count_vec2] THEN ASM_SMT_TAC[]);;

let ABC_RATIONAL_AGREEMENT_SHIFT_EQ = prove
 (`!p s (r:A ring) (S:V#num->bool) (z:V->num->A) z' Q.
        prime p /\ ~(p = 2) /\
        (!v. v IN S ==> z (FST v) IN ring_carrier(abc_witt_w p s r) /\
                        z' (FST v) = z (FST v)) /\
        Q IN ring_carrier(poly_ring r S)
        ==> abc_witt_shift p s r z' Q = abc_witt_shift p s r z Q`,
  ASM_SMT_TAC[abc_witt_shift; ABC_RATIONAL_AGREEMENT_WAEVAL_EQ; ABC_WITT_SHIFT_VEC;
    ABC_WITT_W_SLOT_IN_CARRIER]);;

let ABC_RATIONAL_AGREEMENT_JET_EQ = prove
 (`!p s (r:A ring) (S:V#num->bool) (z:V->num->A) z' d X Y.
        prime p /\ ~(p = 2) /\
        (!v. v IN S ==> z (FST v) IN ring_carrier(abc_witt_w p s r) /\
                        z' (FST v) = z (FST v)) /\
        X IN ring_carrier(poly_ring r S) /\ Y IN ring_carrier(poly_ring r S)
        ==> (abc_witt_jet p s r z' d X Y <=> abc_witt_jet p s r z d X Y)`,
  ASM_SMT_TAC[abc_witt_jet; ABC_RATIONAL_AGREEMENT_SHIFT_EQ; POLY_RING_CLAUSES; RING_SUB]);;

let ABC_RATIONAL_AGREEMENT_DW_WP = prove
 (`!p s (vs:V->bool) G.
        prime p /\ ~(p = 2) /\ G IN ring_carrier(poly_ring integer_ring vs)
        ==> abc_rational_representatives_digit_w p s G IN
            ring_carrier(abc_witt_w p s (abc_witt_wp (integer_mod_ring p) s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `vs:V->bool`; `G:(V->num)->int`]
    ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SUB) THEN
  ASM_SIMP_TAC[ABC_WITT_W_CARRIER; abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET]);;

let ABC_RATIONAL_AGREEMENT_JET_TRANSFER = prove
 (`!p s (r:A ring) (S:V#num->bool) (z:V->num->A) z' d X Y.
        prime p /\ ~(p = 2) /\
        (!v. v IN S ==> z (FST v) IN ring_carrier(abc_witt_w p s r) /\
                        z' (FST v) = z (FST v)) /\
        X IN ring_carrier(poly_ring r S) /\ Y IN ring_carrier(poly_ring r S) /\
        abc_witt_jet p s r z' d X Y
        ==> abc_witt_jet p s r z d X Y`,
  SMT_TAC[ABC_RATIONAL_AGREEMENT_JET_EQ]);;

let ABC_RATIONAL_AGREEMENT_PROD = prove
 (`!p s (vs:V->bool) E Fm (eps:real) Td l.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ abc_rational_form vs E Fm /\ l < 3
        ==> ring_product (poly_ring (integer_mod_ring p) (:V#num)) {i | i < E}
              (\i. poly_pow (integer_mod_ring p)
                     (abc_rational_representatives_digit_w p s
                        (abc_rational_form_g Fm l i) 0)
                     (abc_rational_representatives_powers p s eps Td i)) =
            ring_product (abc_witt_wp (integer_mod_ring p) s) {i | i < E}
              (\i. ring_pow (abc_witt_wp (integer_mod_ring p) s)
                     (abc_rational_eval_u p s (abc_rational_form_g Fm l i))
                     (abc_rational_quota eps Td i)) /\
            ring_product (abc_witt_wp (integer_mod_ring p) s) {i | i < E}
              (\i. ring_pow (abc_witt_wp (integer_mod_ring p) s)
                     (abc_rational_eval_u p s (abc_rational_form_g Fm l i))
                     (abc_rational_quota eps Td i)) IN
            ring_carrier(poly_ring (integer_mod_ring p)
                           {u:V#num | FST u IN vs /\ SND u < s})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < E
        ==> ring_pow (abc_witt_wp (integer_mod_ring p) s)
              (abc_rational_eval_u p s
                 (abc_rational_form_g (Fm:(V)abc_rational_form) l i))
              (abc_rational_quota eps Td i) =
            poly_pow (integer_mod_ring p)
              (abc_rational_representatives_digit_w p s
                 (abc_rational_form_g Fm l i) 0)
              (abc_rational_representatives_powers p s eps Td i) /\
            poly_pow (integer_mod_ring p)
              (abc_rational_representatives_digit_w p s
                 (abc_rational_form_g Fm l i) 0)
              (abc_rational_representatives_powers p s eps Td i) IN
            ring_carrier(poly_ring (integer_mod_ring p)
                           {u:V#num | FST u IN vs /\ SND u < s})`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `abc_rational_representatives_digit_w p s
        (abc_rational_form_g (Fm:(V)abc_rational_form) l i) 0 IN
      ring_carrier(poly_ring (integer_mod_ring p)
                     {u:V#num | FST u IN vs /\ SND u < s})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN
      ASM_SMT_TAC[ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SUB; abc_rational_form];
      ASM_SMT_TAC[ABC_RATIONAL_AGREEMENT_BASE_DW_POW; ABC_RATIONAL_AGREEMENT_POLY_UNIV;
        abc_witt_wp; RING_POW_POLY_RING; abc_rational_form;
        abc_rational_representatives_powers; RING_POW_POW; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product (abc_witt_wp (integer_mod_ring p) s) {i | i < E}
      (\i. ring_pow (abc_witt_wp (integer_mod_ring p) s)
             (abc_rational_eval_u p s
                (abc_rational_form_g (Fm:(V)abc_rational_form) l i))
             (abc_rational_quota eps Td i)) =
    ring_product (poly_ring (integer_mod_ring p)
                    {u:V#num | FST u IN vs /\ SND u < s}) {i | i < E}
      (\i. poly_pow (integer_mod_ring p)
             (abc_rational_representatives_digit_w p s (abc_rational_form_g Fm l i) 0)
             (abc_rational_representatives_powers p s eps Td i))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_product (abc_witt_wp (integer_mod_ring p) s) {i | i < E}
        (\i. poly_pow (integer_mod_ring p)
               (abc_rational_representatives_digit_w p s
                  (abc_rational_form_g (Fm:(V)abc_rational_form) l i) 0)
               (abc_rational_representatives_powers p s eps Td i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
      MATCH_MP_TAC ABC_RATIONAL_SPLIT_PRODUCT_I THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; abc_witt_wp] THEN
      MATCH_MP_TAC POLY_RING_HOMOMORPHISM_I THEN SET_TAC[]];
    REWRITE_TAC[RING_PRODUCT] THEN MATCH_MP_TAC ABC_RATIONAL_SPLIT_PRODUCT_I THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; POLY_RING_HOMOMORPHISM_I; SUBSET_UNIV]]);;

let ABC_RATIONAL_REPRESENTATIVES_JET_REP = prove
 (`!p s (vs:V->bool) E Fm (eps:real) (rho:real) Td f l (z:V->num->int).
        prime p /\ ~(p = 2) /\ ~(s = 0) /\
        abc_rational_form vs E Fm /\ E < p /\ &s * rho <= eps / &2 /\
        f IN ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s)) /\
        abc_vanishing_target_good p s (integer_mod_ring p) eps
          (&Td * &p pow (s - 1)) {l | l < 3}
          (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p))) f /\
        l < 3 /\
        (!i. i IN vs ==> z i IN ring_carrier(abc_witt_w p s (integer_mod_ring p))) /\
        abc_witt_w_low p s (integer_mod_ring p) (abc_witt_wt p) (&1)
          (abc_witt_shift p s (integer_mod_ring p) z o
           abc_rational_representatives_digit_w p s
             (abc_rational_discrepancy (poly_ring integer_ring (:V))
                (abc_rational_form_a E Fm) l))
        ==> abc_witt_jet p s (integer_mod_ring p) z
              (rho * (&Td * &p pow (s - 1)))
              (abc_rational_representatives_common p s E Fm f)
              (poly_mul (integer_mod_ring p)
                 (ring_product (abc_witt_wp (integer_mod_ring p) s) {i | i < E}
                    (\i. ring_pow (abc_witt_wp (integer_mod_ring p) s)
                           (abc_rational_eval_u p s (abc_rational_form_g Fm l i))
                           (abc_rational_quota eps Td i)))
                 (abc_rational_representatives_rep p s E Fm eps rho Td f l))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `dl = abc_rational_representatives_digit_w p s
           (abc_rational_discrepancy (poly_ring integer_ring (:V))
              (abc_rational_form_a E (Fm:(V)abc_rational_form)) l)` THEN
  SUBGOAL_THEN
   `!i. i < E ==> abc_rational_form_g (Fm:(V)abc_rational_form) l i IN
                  ring_carrier(poly_ring integer_ring vs)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[abc_rational_form];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_count_pull p s (integer_mod_ring p)
      (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p)) l) f IN
    ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABC_COUNT_PULL_SLOT; ABC_RATIONAL_FROM_DIR_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_RATIONAL_AGREEMENT_JET_TRANSFER THEN
  MAP_EVERY EXISTS_TAC
   [`{u:V#num | FST u IN vs /\ SND u < s}`;
    `\i:V. if i IN vs then z i else ring_0 (abc_witt_w p s (integer_mod_ring p))`] THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_RATIONAL_REPRESENTATIVES_COMMON_IN THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `poly_mul (integer_mod_ring p) =
      ring_mul (poly_ring (integer_mod_ring p) {u:V#num | FST u IN vs /\ SND u < s})`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; ABC_RATIONAL_AGREEMENT_PROD; ABC_RATIONAL_REPRESENTATIVES_REP_IN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ABC_RATIONAL_AGREEMENT_ADAPTED_EQ] THEN
  MP_TAC(SPEC_ALL ABC_RATIONAL_AGREEMENT_PROD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  ASM_REWRITE_TAC[abc_rational_representatives_rep;
    abc_rational_representatives_inputs] THEN
  MATCH_MP_TAC ABC_RESIDUAL_JET_SUBSTITUTE THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[POLY_RING_IMP_POLYNOMIAL];
    MATCH_MP_TAC ABC_RESIDUAL_EXTRACT THEN
    EXISTS_TAC
     `\i:num. ((&(abc_rational_pow_idx i) - &1) / &2 -
               &3 / &2 * eps * &(abc_rational_pow_idx i)) *
              (&Td * &p pow (s - 1))` THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[abc_rational_pow_idx; abc_vanishing_target_good; abc_vanishing_dir_good;
      ABC_RATIONAL_AGREEMENT_POWERS_LE];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    ASM_SMT_TAC[ABC_RATIONAL_AGREEMENT_DW_WP];
    ASM_SMT_TAC[ABC_RATIONAL_AGREEMENT_DW_WP; ABC_RATIONAL_REPRESENTATIVES_DISC_IN];
    ASM_SMT_TAC[ABC_RATIONAL_AGREEMENT_DW_WP; ABC_RATIONAL_REPRESENTATIVES_A_IN;
      abc_rational_complement_coord];
    SUBGOAL_THEN
     `abc_witt_shift p s (integer_mod_ring p)
        (\i:V. if i IN vs then z i
               else ring_0 (abc_witt_w p s (integer_mod_ring p))) o
      (dl:num->(V#num->num)->int) =
      abc_witt_shift p s (integer_mod_ring p) z o dl`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC ABC_RATIONAL_AGREEMENT_SHIFT_EQ THEN
    EXISTS_TAC `{u:V#num | FST u IN vs /\ SND u < s}` THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `s:num`] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "dl" THEN MATCH_MP_TAC ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SUB THEN
    ASM_SMT_TAC[ABC_RATIONAL_REPRESENTATIVES_DISC_IN]]);;
