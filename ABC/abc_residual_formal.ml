(* ========================================================================= *)
(* Removing the powers on independent variables (section 4.5 of the abc      *)
(* paper). The expansion abc_residual_formal evaluates the auxiliary         *)
(* polynomial f (in the coordinates of one direction) at                     *)
(* ((product of G i ^ e i) + Delta, Y) with independent Witt variables       *)
(* G i, Delta, Y; abc_residual_kept keeps the terms of weight at most rho    *)
(* in the increment Delta; abc_residual_residual divides the kept part by    *)
(* the product of the powers (G i)_0 ^ b i of the base slots of the factor   *)
(* variables.                                                                *)
(*                                                                           *)
(*   (I)abc_residual_var           the type of the variables                 *)
(*   abc_residual_var_factor i, abc_residual_var_inc,                        *)
(*   abc_residual_var_other        its constructors: G i, Delta, Y           *)
(*   abc_residual_var_assign g inc other  the function on the variables      *)
(*                                 with the values g i, inc, other           *)
(*   abc_residual_var_base i       the base slot of G i                      *)
(*   abc_residual_inc_wt p         the weight in the increment               *)
(*   abc_residual_formal p s r t e f       the expansion                     *)
(*   abc_residual_kept p s r t rho e f     its kept part                     *)
(*   abc_residual_residual p s r t rho e b f  the residual                   *)
(*   ABC_RESIDUAL_FORMAL_IN_CARRIER, _KEPT_IN_CARRIER,                       *)
(*   _RESIDUAL_IN_CARRIER          the three are in abc_witt_wp r s          *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_witt_defs.ml,                            *)
(* ABC/abc_witt_axis_powers.ml and ABC/abc_count_statement.ml).              *)
(* - (I)abc_residual_var is a type of define_type (with                      *)
(*   ABC_RESIDUAL_VAR_INDUCT and ABC_RESIDUAL_VAR_RECURSION), with the       *)
(*   three constructors above; the slot variables have type                  *)
(*   (I)abc_residual_var#num, and the polynomials in them are                *)
(*   abc_witt_wp r s at that type. abc_residual_var_base i is the pair       *)
(*   (abc_residual_var_factor i,0) (slot 0; ~(s = 0) is a hypothesis of the  *)
(*   lemmas that need it).                                                   *)
(* - The coefficient ring is r, of type A ring. The factors are indexed by   *)
(*   a FINITE set t:I->bool, an explicit argument of abc_residual_formal,    *)
(*   abc_residual_kept and abc_residual_residual (the product is the         *)
(*   ring_product over t, the division is abc_witt_div_axes t). The Witt     *)
(*   length s and the prime p are explicit.                                  *)
(* - The polynomials in two Witt vectors are poly_ring r (abc_count_slot s)  *)
(*   of ABC/abc_count_statement.ml; f is any f:(num#num->num)->A (a          *)
(*   statement about f assumes it in that carrier; the typing lemmas below   *)
(*   only need ring_polynomial r f). The vector of the two Witt vectors is   *)
(*   abc_count_vec2 of ABC/abc_count_statement.ml (hence the needs line).    *)
(*   The Witt vector operations of the substituted vector (sum, product,     *)
(*   powers) are those of the ring                                           *)
(*   abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num)); the            *)
(*   evaluation is abc_witt_waeval with the algebra map poly_const r.        *)
(* - The kept part is formed with abc_witt_keep r and the weight             *)
(*   abc_witt_weight (abc_residual_inc_wt p) of a monomial;                  *)
(*   abc_residual_inc_wt p is abc_witt_scaled_wt p of the weight function    *)
(*   abc_residual_var_assign (\i. &0) (&1) (&0).                             *)
(* - The truncation weight is rho (r is the ring).                           *)
(* - Proofs: the Witt vector operations over poly_ring r S, for a set S of   *)
(*   variables (abc_witt_wp r s is the case S = {v | SND v < s}), agree with *)
(*   those over poly_ring r (:(I)abc_residual_var#num) on the vectors of the *)
(*   subring (ABC_WITT_W_MAP with the inclusion I). Lemmas                   *)
(*   ABC_RESIDUAL_FORMAL_IN_SUBRING, ABC_RESIDUAL_W_INCL_LEMMA,              *)
(*   ABC_RESIDUAL_WX_IN_LEMMA and ABC_RESIDUAL_DIV_MONOMIAL_IN_LEMMA (also   *)
(*   used in other files ABC/abc_residual_*.ml).                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_axis_powers.ml";;
needs "ABC/abc_witt_defs.ml";;
needs "ABC/abc_count_statement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The variables of the expansion.                                           *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_VAR_INDUCT,ABC_RESIDUAL_VAR_RECURSION = define_type
  "abc_residual_var = abc_residual_var_factor A
                    | abc_residual_var_inc
                    | abc_residual_var_other";;

let abc_residual_var_assign = define
 `(!(g:I->B) (inc:B) (other:B) i.
     abc_residual_var_assign g inc other (abc_residual_var_factor i) = g i) /\
  (!(g:I->B) (inc:B) (other:B).
     abc_residual_var_assign g inc other abc_residual_var_inc = inc) /\
  (!(g:I->B) (inc:B) (other:B).
     abc_residual_var_assign g inc other abc_residual_var_other = other)`;;

let abc_residual_var_base = new_definition
 `abc_residual_var_base (i:I) = (abc_residual_var_factor i,0)`;;

let abc_residual_inc_wt = new_definition
 `abc_residual_inc_wt (p:num) =
    abc_witt_scaled_wt p
      (abc_residual_var_assign (\i:I. &0) (&1) (&0))`;;

(* ------------------------------------------------------------------------- *)
(* The formal expansion, its kept part and the residual.                     *)
(* ------------------------------------------------------------------------- *)

let abc_residual_formal = new_definition
 `abc_residual_formal (p:num) (s:num) (r:A ring) (t:I->bool) (e:I->num)
                      (f:(num#num->num)->A) =
    abc_witt_waeval (r,poly_ring r (:(I)abc_residual_var#num)) (poly_const r)
      (abc_count_vec2
         (ring_add (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num)))
            (ring_product
               (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num))) t
               (\i. ring_pow
                      (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num)))
                      (abc_witt_wx r s (abc_residual_var_factor i)) (e i)))
            (abc_witt_wx r s abc_residual_var_inc))
         (abc_witt_wx r s abc_residual_var_other))
      f`;;

let abc_residual_kept = new_definition
 `abc_residual_kept (p:num) (s:num) (r:A ring) (t:I->bool) (rho:real)
                    (e:I->num) (f:(num#num->num)->A) =
    abc_witt_keep r
      (\m. abc_witt_weight (abc_residual_inc_wt p) m <= rho)
      (abc_residual_formal p s r t e f)`;;

let abc_residual_residual = new_definition
 `abc_residual_residual (p:num) (s:num) (r:A ring) (t:I->bool) (rho:real)
                        (e:I->num) (b:I->num) (f:(num#num->num)->A) =
    abc_witt_div_axes t (abc_residual_kept p s r t rho e f)
                      abc_residual_var_base b`;;

(* ------------------------------------------------------------------------- *)
(* Typing facts: the values are in abc_witt_wp r s.                          *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_W_INCL_LEMMA = prove
 (`!p s (r:A ring) (S:B->bool).
        prime p /\ ~(p = 2)
        ==> ring_homomorphism (abc_witt_w p s (poly_ring r S),
                               abc_witt_w p s (poly_ring r (:B))) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `poly_ring (r:A ring) (S:B->bool)`;
                 `poly_ring (r:A ring) (:B)`; `I:((B->num)->A)->((B->num)->A)`]
                ABC_WITT_W_MAP) THEN
  ASM_SMT_TAC[POLY_RING_HOMOMORPHISM_I; FUN_EQ_THM; I_O_ID;
    I_THM]);;

let ABC_RESIDUAL_WX_IN_LEMMA = prove
 (`!p s (r:A ring) (k:V).
        prime p /\ ~(p = 2)
        ==> abc_witt_wx r s k IN
            ring_carrier(abc_witt_w p s (abc_witt_wp r s))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABC_WITT_W_CARRIER; ABC_WITT_WX_WP;
    abc_witt_wx; abc_witt_wp; POLY_RING_CLAUSES; GSYM NOT_LE]);;

let ABC_RESIDUAL_FORMAL_IN_SUBRING = prove
 (`!p s (r:A ring) (t:I->bool) e f (S:(I)abc_residual_var#num->bool).
        prime p /\ ~(p = 2) /\ FINITE t /\ ring_polynomial r f /\
        (!i. i IN t
             ==> abc_witt_wx r s (abc_residual_var_factor i) IN
                 ring_carrier(abc_witt_w p s (poly_ring r S))) /\
        abc_witt_wx r s abc_residual_var_inc IN
        ring_carrier(abc_witt_w p s (poly_ring r S)) /\
        abc_witt_wx r s abc_residual_var_other IN
        ring_carrier(abc_witt_w p s (poly_ring r S))
        ==> abc_residual_formal p s r t e f IN ring_carrier(poly_ring r S)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`;
                 `S:(I)abc_residual_var#num->bool`]
                ABC_RESIDUAL_W_INCL_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_add (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num)))
      (ring_product (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num))) t
         (\i. ring_pow
                (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num)))
                (abc_witt_wx r s (abc_residual_var_factor i)) ((e:I->num) i)))
      (abc_witt_wx r s abc_residual_var_inc) =
    ring_add
     (abc_witt_w p s (poly_ring (r:A ring) (S:(I)abc_residual_var#num->bool)))
      (ring_product (abc_witt_w p s (poly_ring r S)) t
         (\i. ring_pow (abc_witt_w p s (poly_ring r S))
                (abc_witt_wx r s (abc_residual_var_factor i)) (e i)))
      (abc_witt_wx r s abc_residual_var_inc)`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [REWRITE_RULE[I_THM] (MATCH_MP RING_HOMOMORPHISM_ADD th); RING_PRODUCT;
       REWRITE_RULE[I_THM]
       (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_PRODUCT_POW)
         th)]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[abc_residual_formal; abc_witt_waeval] THEN
  SUBGOAL_THEN
   `!x. (!v. x v IN ring_carrier(poly_ring r S))
        ==> poly_extend (r,poly_ring r (:(I)abc_residual_var#num))
              (poly_const r) x (f:(num#num->num)->A) IN
            ring_carrier(poly_ring r S)`
  MATCH_MP_TAC THENL
   [X_GEN_TAC `x:num#num->((I)abc_residual_var#num->num)->A` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `poly_ring (r:A ring) (S:(I)abc_residual_var#num->bool)`;
      `poly_ring (r:A ring) (:(I)abc_residual_var#num)`;
      `poly_const (r:A ring):A->((I)abc_residual_var#num->num)->A`;
      `(:num#num)`; `x:num#num->((I)abc_residual_var#num->num)->A`;
      `I:(((I)abc_residual_var#num->num)->A)->
         (((I)abc_residual_var#num->num)->A)`;
      `f:(num#num->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; SUBSET; FORALL_IN_IMAGE;
        RING_HOMOMORPHISM_POLY_CONST] THEN
      MATCH_MP_TAC POLY_RING_HOMOMORPHISM_I THEN REWRITE_TAC[SUBSET_UNIV];
      ASM_SMT_TAC[I_THM; I_O_ID; POLY_EXTEND]];
    ALL_TAC] THEN
  REWRITE_TAC[abc_count_vec2] THEN ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER;
    RING_ADD; RING_PRODUCT]);;

let ABC_RESIDUAL_FORMAL_IN_CARRIER = prove
 (`!p s (r:A ring) (t:I->bool) e f.
        prime p /\ ~(p = 2) /\ FINITE t /\
        ring_polynomial r f
        ==> abc_residual_formal p s r t e f IN ring_carrier(abc_witt_wp r s)`,
  ASM_SMT_TAC[abc_witt_wp; ABC_RESIDUAL_FORMAL_IN_SUBRING;
    ABC_RESIDUAL_WX_IN_LEMMA]);;

let ABC_RESIDUAL_KEPT_IN_CARRIER = prove
 (`!p s (r:A ring) (t:I->bool) rho e f.
        prime p /\ ~(p = 2) /\ FINITE t /\
        ring_polynomial r f
        ==> abc_residual_kept p s r t rho e f IN ring_carrier(abc_witt_wp r s)`,
  ASM_SMT_TAC[abc_residual_kept; abc_witt_wp; ABC_WITT_KEEP_POLYNOMIAL;
    ABC_RESIDUAL_FORMAL_IN_CARRIER]);;

let ABC_RESIDUAL_DIV_MONOMIAL_IN_LEMMA = prove
 (`!(r:A ring) (S:V->bool) (f:(V->num)->A) m.
        f IN ring_carrier(poly_ring r S)
        ==> abc_witt_div_monomial f m IN ring_carrier(poly_ring r S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ABC_WITT_DIV_MONOMIAL_POLYNOMIAL] THEN
  UNDISCH_TAC `poly_vars r (f:(V->num)->A) SUBSET S` THEN
  REWRITE_TAC[poly_vars; abc_witt_div_monomial; SUBSET; IN_UNIONS;
              IN_ELIM_THM] THEN
  MESON_TAC[MONOMIAL_VARS_MUL; IN_UNION]);;

let ABC_RESIDUAL_RESIDUAL_IN_CARRIER = prove
 (`!p s (r:A ring) (t:I->bool) rho e b f.
        prime p /\ ~(p = 2) /\ FINITE t /\
        ring_polynomial r f
        ==> abc_residual_residual p s r t rho e b f
            IN ring_carrier(abc_witt_wp r s)`,
  ASM_SMT_TAC[abc_residual_residual; abc_witt_div_axes; abc_witt_wp;
    ABC_RESIDUAL_DIV_MONOMIAL_IN_LEMMA; ABC_RESIDUAL_KEPT_IN_CARRIER]);;
