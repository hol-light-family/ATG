(* ========================================================================= *)
(* Witnesses for the residual condition abc_rational_has_residual: the       *)
(* slot expansion abc_rational_representatives_digit_w of an integer         *)
(* polynomial (a Witt vector of Witt polynomials), the powers removed        *)
(* formally (abc_rational_representatives_powers), the inputs substituted    *)
(* into the formal expansion in direction l (factors, discrepancy,           *)
(* complementary entry: abc_rational_representatives_inputs), the common     *)
(* polynomial Phi (the auxiliary polynomial at the digit expansions of the   *)
(* first two entries: abc_rational_representatives_common) and the           *)
(* representative in direction l (the residual of the pulled-back            *)
(* auxiliary polynomial, evaluated at the inputs:                            *)
(* abc_rational_representatives_rep).                                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Witt conventions of ABC/abc_witt_defs.ml: the expansion is              *)
(*   abc_witt_expand_w, the evaluation into the polynomial ring              *)
(*   poly_ring (integer_mod_ring p) (:V#num) is abc_witt_waeval with the     *)
(*   algebra map poly_const; the formal expansion and the residual           *)
(*   (abc_residual_var_assign, abc_residual_residual) as in                  *)
(*   ABC/abc_residual_formal.ml (index set the x < E, variables of type      *)
(*   (num)abc_residual_var); the pull is abc_count_pull of                   *)
(*   ABC/abc_count_statement.ml; abc_rational_from_dir,                      *)
(*   abc_rational_discrepancy and abc_rational_complement_coord as in        *)
(*   ABC/abc_rational_directions.ml (the discrepancy of                      *)
(*   abc_rational_form_a E Fm in the integer polynomial ring                 *)
(*   poly_ring integer_ring (:V)).                                           *)
(* - abc_rational_representatives_digit_w p s g is the expansion of          *)
(*   ring_of_int o g, with ring_of_int of the Witt ring.                     *)
(* - abc_rational_representatives_inputs, _common, _rep take E as an         *)
(*   explicit argument; the field is integer_mod_ring p.                     *)
(* - ABC_RATIONAL_REPRESENTATIVES_COMMON_IN and _REP_IN: the common          *)
(*   polynomial and the representatives are polynomials in the slot          *)
(*   variables of vs.                                                        *)
(* - The proof of ABC_RATIONAL_REPRESENTATIVES_REP_IN uses the variable      *)
(*   restriction of the residual: by ABC_RESIDUAL_ST_LEMMA and               *)
(*   ABC_RESIDUAL_WAEVAL_RESTRICT_LEMMA of ABC/abc_residual_substitute.ml    *)
(*   the inputs beyond E may be replaced by zero vectors                     *)
(*   (ABC_RATIONAL_REPRESENTATIVES_REP_RESTRICT); auxiliary lemmas           *)
(*   ABC_RATIONAL_REPRESENTATIVES_WAEVAL_SUB, _WX_SUB, _EXPAND_SUB,          *)
(*   _DIGIT_W_SUB, _DIGIT_W_SLOT, _A_IN, _DISC_IN (polynomials in the slot   *)
(*   variables).                                                             *)
(* - Variables: the form and the parameter T are Fm and Td (F and T are HOL  *)
(*   constants).                                                             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_rational_residual_lemma.ml";;
needs "ABC/abc_residual_formal.ml";;
needs "ABC/abc_residual_substitute.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_rational_representatives_digit_w = new_definition
 `abc_rational_representatives_digit_w (p:num) (s:num) (g:(V->num)->int) =
    abc_witt_expand_w p s (integer_mod_ring p)
      (ring_of_int (abc_witt_w p s (integer_mod_ring p)) o g)`;;

let abc_rational_representatives_powers = new_definition
 `abc_rational_representatives_powers (p:num) (s:num) (eps:real) (Td:num)
                                      (i:num) =
    p EXP (s - 1) * abc_rational_quota eps Td i`;;

let abc_rational_representatives_inputs = new_definition
 `abc_rational_representatives_inputs (p:num) (s:num) (E:num)
                                      (Fm:(V)abc_rational_form) (l:num) =
    abc_residual_var_assign
      (\i:num. abc_rational_representatives_digit_w p s
                 (abc_rational_form_g Fm l i))
      (abc_rational_representatives_digit_w p s
         (abc_rational_discrepancy (poly_ring integer_ring (:V))
            (abc_rational_form_a E Fm) l))
      (abc_rational_representatives_digit_w p s
         (abc_rational_form_a E Fm (abc_rational_complement_coord l)))`;;

let abc_rational_representatives_common = new_definition
 `abc_rational_representatives_common (p:num) (s:num) (E:num)
                                      (Fm:(V)abc_rational_form)
                                      (f:(num#num->num)->int) =
    abc_witt_waeval (integer_mod_ring p,poly_ring (integer_mod_ring p) (:V#num))
      (poly_const (integer_mod_ring p))
      (abc_count_vec2
         (abc_rational_representatives_digit_w p s (abc_rational_form_a E Fm 0))
         (abc_rational_representatives_digit_w p s (abc_rational_form_a E Fm 1)))
      f`;;

let abc_rational_representatives_rep = new_definition
 `abc_rational_representatives_rep (p:num) (s:num) (E:num)
                                   (Fm:(V)abc_rational_form) (eps:real)
                                   (rho:real) (Td:num)
                                   (f:(num#num->num)->int) (l:num) =
    abc_witt_waeval (integer_mod_ring p,poly_ring (integer_mod_ring p) (:V#num))
      (poly_const (integer_mod_ring p))
      (abc_rational_representatives_inputs p s E Fm l)
      (abc_residual_residual p s (integer_mod_ring p) {i | i < E}
         (rho * (&Td * &p pow (s - 1))) abc_rational_pow_idx
         (abc_rational_representatives_powers p s eps Td)
         (abc_count_pull p s (integer_mod_ring p)
            (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p)) l) f))`;;

let ABC_RATIONAL_REPRESENTATIVES_WAEVAL_SUB = prove
 (`!(r:A ring) (S:W->bool) (x:V->num->(W->num)->A) f.
        ring_polynomial r f /\ (!i j. x i j IN ring_carrier(poly_ring r S))
        ==> abc_witt_waeval (r,poly_ring r (:W)) (poly_const r) x f IN
            ring_carrier(poly_ring r S)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_waeval] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_ring (r:A ring) (S:W->bool)`;
                 `poly_ring (r:A ring) (:W)`;
                 `poly_const (r:A ring):A->(W->num)->A`; `(:V#num)`;
                 `\v:V#num. (x:V->num->(W->num)->A) (FST v) (SND v)`;
                 `I:((W->num)->A)->((W->num)->A)`; `f:(V#num->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_RING_HOMOMORPHISM_I];
    ASM_SMT_TAC[I_THM; I_O_ID; POLY_EXTEND]]);;

let ABC_RATIONAL_REPRESENTATIVES_WX_SUB = prove
 (`!p s (r:A ring) (vs:V->bool) v.
        prime p /\ ~(p = 2) /\ v IN vs
        ==> abc_witt_wx r s v IN
            ring_carrier(abc_witt_w p s
              (poly_ring r {u:V#num | FST u IN vs /\ SND u < s}))`,
  MATCH_ACCEPT_TAC ABC_RATIONAL_SPLIT_WX_SUB);;

let ABC_RATIONAL_REPRESENTATIVES_EXPAND_SUB = prove
 (`!p s (r:A ring) (vs:V->bool) (G:(V->num)->num->A).
        prime p /\ ~(p = 2) /\
        G IN ring_carrier(poly_ring (abc_witt_w p s r) vs)
        ==> abc_witt_expand_w p s r G IN
            ring_carrier(abc_witt_w p s
              (poly_ring r {u:V#num | FST u IN vs /\ SND u < s}))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_expand_w] THEN
  MP_TAC(ISPECL
   [`abc_witt_w p s (r:A ring)`;
    `abc_witt_w p s (poly_ring (r:A ring) {u:V#num | FST u IN vs /\ SND u < s})`;
    `abc_witt_w p s (poly_ring (r:A ring) (:V#num))`;
    `\a:num->A. (poly_const (r:A ring):A->(V#num->num)->A) o a`; `vs:V->bool`;
    `abc_witt_wx (r:A ring) s:V->num->(V#num->num)->A`;
    `I:(num->(V#num->num)->A)->(num->(V#num->num)->A)`;
    `G:(V->num)->num->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_RESIDUAL_W_INCL_LEMMA; SUBSET; FORALL_IN_IMAGE; ABC_WITT_W_MAP;
      RING_HOMOMORPHISM_POLY_CONST; ABC_RATIONAL_REPRESENTATIVES_WX_SUB];
    ASM_SMT_TAC[I_THM; I_O_ID; POLY_EXTEND]]);;

let ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SUB = prove
 (`!p s (vs:V->bool) g.
        prime p /\ ~(p = 2) /\ g IN ring_carrier(poly_ring integer_ring vs)
        ==> abc_rational_representatives_digit_w p s g IN
            ring_carrier(abc_witt_w p s
              (poly_ring (integer_mod_ring p)
                 {u:V#num | FST u IN vs /\ SND u < s}))`,
  ASM_SMT_TAC[abc_rational_representatives_digit_w;
    ABC_RATIONAL_REPRESENTATIVES_EXPAND_SUB; IN_RING_POLYNOMIAL_CARRIER_COMPOSE;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let ABC_RATIONAL_REPRESENTATIVES_A_IN = prove
 (`!(vs:V->bool) E Fm l.
        abc_rational_form vs E Fm /\ l < 3
        ==> abc_rational_form_a E Fm l IN ring_carrier(poly_ring integer_ring vs)`,
  REWRITE_TAC[abc_rational_form; abc_rational_form_a] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`poly_ring integer_ring (:V)`;
    `\p:(V->num)->int. p IN ring_carrier(poly_ring integer_ring vs)`]
   RING_PRODUCT_CLOSED)) THEN
  ASM_SMT_TAC[RING_1; POLY_RING_CLAUSES; RING_MUL;
    RING_POW]);;

let ABC_RATIONAL_REPRESENTATIVES_DISC_IN = prove
 (`!(vs:V->bool) E Fm l.
        abc_rational_form vs E Fm
        ==> abc_rational_discrepancy (poly_ring integer_ring (:V))
              (abc_rational_form_a E Fm) l IN
            ring_carrier(poly_ring integer_ring vs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_discrepancy] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPEC `poly_ring integer_ring (vs:V->bool)` RING_0) THEN
    REWRITE_TAC[POLY_RING_CLAUSES]] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring integer_ring (:V)) = ring_sub (poly_ring integer_ring vs) /\
    ring_add (poly_ring integer_ring (:V)) = ring_add (poly_ring integer_ring vs)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD; ABC_RATIONAL_REPRESENTATIVES_A_IN; ARITH]);;

let ABC_RATIONAL_REPRESENTATIVES_COMMON_IN = prove
 (`!p s (vs:V->bool) E Fm f.
        prime p /\ ~(p = 2) /\ abc_rational_form vs E Fm /\
        f IN ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s))
        ==> abc_rational_representatives_common p s E Fm f IN
            ring_carrier(poly_ring (integer_mod_ring p)
                           {v:V#num | FST v IN vs /\ SND v < s})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_rational_representatives_common] THEN
  MATCH_MP_TAC ABC_RATIONAL_REPRESENTATIVES_WAEVAL_SUB THEN CONJ_TAC THENL
   [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL];
    REWRITE_TAC[abc_count_vec2] THEN REPEAT GEN_TAC THEN
    COND_CASES_TAC THEN
    MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    ASM_SMT_TAC[ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SUB;
      ABC_RATIONAL_REPRESENTATIVES_A_IN]]);;

let ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SLOT = prove
 (`!p s (G:(V->num)->int) j.
        prime p /\ ~(p = 2)
        ==> abc_rational_representatives_digit_w p s G j IN
            ring_carrier(poly_ring (integer_mod_ring p) (:V#num))`,
  ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER; abc_rational_representatives_digit_w;
    ABC_WITT_EXPAND_W_IN_CARRIER]);;

(* The representative only involves the factor inputs below E: the others    *)
(* may be replaced by zero vectors.                                          *)
let ABC_RATIONAL_REPRESENTATIVES_REP_RESTRICT = prove
 (`!p s E (Fm:(V)abc_rational_form) (eps:real) (rho:real) Td f l.
        prime p /\ ~(p = 2)
        ==> abc_rational_representatives_rep p s E Fm eps rho Td f l =
            abc_witt_waeval
              (integer_mod_ring p,poly_ring (integer_mod_ring p) (:V#num))
              (poly_const (integer_mod_ring p))
              (abc_residual_var_assign
                 (\i. if i < E
                      then abc_rational_representatives_digit_w p s
                             (abc_rational_form_g Fm l i)
                      else (\j. poly_0 (integer_mod_ring p)))
                 (abc_rational_representatives_digit_w p s
                    (abc_rational_discrepancy (poly_ring integer_ring (:V))
                       (abc_rational_form_a E Fm) l))
                 (abc_rational_representatives_digit_w p s
                    (abc_rational_form_a E Fm (abc_rational_complement_coord l))))
              (abc_residual_residual p s (integer_mod_ring p) {i | i < E}
                 (rho * (&Td * &p pow (s - 1))) abc_rational_pow_idx
                 (abc_rational_representatives_powers p s eps Td)
                 (abc_count_pull p s (integer_mod_ring p)
                    (abc_rational_from_dir (abc_witt_w p s (integer_mod_ring p)) l)
                    f))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[abc_rational_representatives_rep; abc_rational_representatives_inputs] THEN
  MATCH_MP_TAC ABC_RESIDUAL_WAEVAL_RESTRICT_LEMMA THEN EXISTS_TAC `{i:num | i < E}` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SLOT;
               ABC_RESIDUAL_ST_LEMMA; FINITE_NUMSEG_LT; abc_count_pull; RING_POLYNOMIAL;
               ABC_WITT_WAEVAL_IN_CARRIER]);;

let ABC_RATIONAL_REPRESENTATIVES_REP_IN = prove
 (`!p s (vs:V->bool) E Fm (eps:real) (rho:real) Td f l.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ abc_rational_form vs E Fm /\
        f IN ring_carrier(poly_ring (integer_mod_ring p) (abc_count_slot s)) /\
        l < 3
        ==> abc_rational_representatives_rep p s E Fm eps rho Td f l IN
            ring_carrier(poly_ring (integer_mod_ring p)
                           {v:V#num | FST v IN vs /\ SND v < s})`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_RATIONAL_REPRESENTATIVES_REP_RESTRICT] THEN
  MATCH_MP_TAC ABC_RATIONAL_REPRESENTATIVES_WAEVAL_SUB THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_WP_RING_POLYNOMIAL; ABC_RESIDUAL_RESIDUAL_IN_CARRIER;
     FINITE_NUMSEG_LT;
     abc_count_pull; RING_POLYNOMIAL; ABC_WITT_WAEVAL_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(G:(V->num)->int) j. G IN ring_carrier(poly_ring integer_ring vs)
        ==> abc_rational_representatives_digit_w p s G j IN
            ring_carrier(poly_ring (integer_mod_ring p)
                           {v:V#num | FST v IN vs /\ SND v < s})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    ASM_SMT_TAC[ABC_RATIONAL_REPRESENTATIVES_DIGIT_W_SUB];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN
  REWRITE_TAC[abc_residual_var_assign] THEN ASM_SMT_TAC[abc_rational_form; RING_0;
    POLY_RING_CLAUSES; ABC_RATIONAL_REPRESENTATIVES_DISC_IN;
    ABC_RATIONAL_REPRESENTATIVES_A_IN; abc_rational_complement_coord]);;
