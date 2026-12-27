(* ========================================================================= *)
(* Substituting after truncation. The terms discarded from the formal        *)
(* expansion have high weight in the increment                               *)
(* (ABC_RESIDUAL_HIGH_FORMAL_SUB_KEPT); evaluating the formal expansion at   *)
(* Witt vectors g, Delta, y is evaluating f at the pair                      *)
(* ((product of g i ^ e i) + Delta, y) (ABC_RESIDUAL_WAEVAL_FORMAL); if the  *)
(* increment Delta vanishes to high weighted order in each slot after the    *)
(* shift by z, the substitution of the residual recovers the original jet    *)
(* (ABC_RESIDUAL_JET_SUBSTITUTE).                                            *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_residual_formal.ml and                   *)
(* ABC/abc_witt_eval.ml).                                                    *)
(* - ABC_RESIDUAL_WAEVAL_FORMAL: the algebra over r is a ring a:B ring with  *)
(*   a ring homomorphism h from r (the algebra map, explicit as in           *)
(*   ABC/abc_witt_defs.ml); the Witt vectors are g:I->num->B, Delta,         *)
(*   y:num->B in the carrier of abc_witt_w p s a (g i for i IN t only: the   *)
(*   expansion involves only the factor variables of t); the Witt operations *)
(*   of the substituted vector are those of abc_witt_w p s a; the assignment *)
(*   of g, Delta, y to the variables is abc_residual_var_assign g Delta y (a *)
(*   tuple of Witt vectors indexed by the variables).                        *)
(* - ABC_RESIDUAL_JET_SUBSTITUTE: the target algebra is the polynomial ring  *)
(*   of the Witt slot variables V#num with the algebra map poly_const r, and *)
(*   the Witt vectors of polynomials are elements of                         *)
(*   abc_witt_w p s (poly_ring r (:V#num)) (the convention of                *)
(*   ABC/abc_witt_defs.ml); the typing of g is                               *)
(*   g i IN ring_carrier(abc_witt_w p s (abc_witt_wp r s)), likewise for     *)
(*   Delta and y. The shift by z applied to Delta is                         *)
(*   abc_witt_shift p s r z o Delta; the lower bound is                      *)
(*   abc_witt_w_low p s r; the base component of g i is g i 0. The           *)
(*   hypothesis of exact division is the equation in the form of             *)
(*   ABC_WITT_PROD_MUL_DIV_AXES.                                             *)
(* - The statements with the Witt ring assume prime p /\ ~(p = 2)            *)
(*   (ABC/abc_witt_vec.ml: the Witt vectors form a ring only for odd         *)
(*   primes); the typing of f is ring_polynomial r f; the real parameter is  *)
(*   rho.                                                                    *)
(* - Proofs: the expansion and its kept and residual parts only involve the  *)
(*   variables of the factors in t and of Delta, y (ABC_RESIDUAL_ST_LEMMA),  *)
(*   so g may be replaced off t by zero vectors                              *)
(*   (ABC_RESIDUAL_WAEVAL_RESTRICT_LEMMA); then the evaluation is a ring     *)
(*   homomorphism and ABC_WITT_ALG_HOM_WAEVAL applies                        *)
(*   (ABC_RESIDUAL_WAEVAL_TOTAL_LEMMA). ABC_RESIDUAL_JET_SUBSTITUTE applies  *)
(*   ABC_WITT_HIGH_SUBST to the shift of that evaluation. Further lemmas:    *)
(*   ABC_RESIDUAL_FORMAL_SUBRING_LEMMA, ABC_RESIDUAL_WX_SUBRING_LEMMA and    *)
(*   ABC_RESIDUAL_W_WP_LEMMA.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_residual_formal.ml";;
needs "ABC/abc_witt_weights_subst.ml";;
needs "ABC/abc_witt_eval.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The discarded terms.                                                      *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_HIGH_FORMAL_SUB_KEPT = prove
 (`!p s (r:A ring) (t:I->bool) rho e f.
        FINITE t
        ==> abc_witt_high r (abc_residual_inc_wt p) rho
              (poly_sub r (abc_residual_formal p s r t e f)
                          (abc_residual_kept p s r t rho e f))`,
  ASM_SMT_TAC[abc_witt_high; abc_witt_on_supp; abc_residual_kept; poly_sub;
    abc_witt_keep; RING_SUB_REFL; abc_residual_formal;
    abc_witt_waeval; POLY_MONOMIAL_IN_CARRIER; POLY_EXTEND]);;

(* ------------------------------------------------------------------------- *)
(* Evaluating the formal expansion.                                          *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_FORMAL_SUBRING_LEMMA = prove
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
  MATCH_ACCEPT_TAC ABC_RESIDUAL_FORMAL_IN_SUBRING);;

let ABC_RESIDUAL_WX_SUBRING_LEMMA = prove
 (`!p s (r:A ring) (k:V) S.
        prime p /\ ~(p = 2) /\ (!j. (k,j) IN S)
        ==> abc_witt_wx r s k IN ring_carrier(abc_witt_w p s (poly_ring r S))`,
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; abc_witt_wx; POLY_RING_CLAUSES; POLY_VAR;
    RING_0]);;

let ABC_RESIDUAL_ST_LEMMA = prove
 (`!p s (r:A ring) (t:I->bool) rho e b f.
        prime p /\ ~(p = 2) /\ FINITE t /\ ring_polynomial r f
        ==> abc_residual_formal p s r t e f IN
            ring_carrier(poly_ring r
              {v | !i. FST v = abc_residual_var_factor i ==> i IN t}) /\
            abc_residual_kept p s r t rho e f IN
            ring_carrier(poly_ring r
              {v | !i. FST v = abc_residual_var_factor i ==> i IN t}) /\
            abc_residual_residual p s r t rho e b f IN
            ring_carrier(poly_ring r
              {v | !i. FST v = abc_residual_var_factor i ==> i IN t})`,
  ASM_SMT_TAC[ABC_RESIDUAL_FORMAL_SUBRING_LEMMA; ABC_RESIDUAL_WX_SUBRING_LEMMA;
    abc_residual_kept; ABC_WITT_KEEP_POLYNOMIAL;
    abc_residual_residual; abc_witt_div_axes;
      ABC_RESIDUAL_DIV_MONOMIAL_IN_LEMMA]);;

let ABC_RESIDUAL_WAEVAL_RESTRICT_LEMMA = prove
 (`!(r:A ring) (a:B ring) h (t:I->bool) g g' Delta y q.
        (!i. i IN t ==> g' i = g i) /\
        (!i j. i IN t ==> g i j IN ring_carrier a) /\
        (!j. Delta j IN ring_carrier a) /\ (!j. y j IN ring_carrier a) /\
        q IN ring_carrier(poly_ring r
               {v | !i. FST v = abc_residual_var_factor i ==> i IN t})
        ==> abc_witt_waeval (r,a) h (abc_residual_var_assign g Delta y) q =
            abc_witt_waeval (r,a) h (abc_residual_var_assign g' Delta y) q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_witt_waeval] THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `{v:(I)abc_residual_var#num |
               !i. FST v = abc_residual_var_factor i ==> i IN t}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM] THEN CONJ_TAC THEN
  MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN
  ASM_SIMP_TAC[abc_residual_var_assign]);;

let ABC_RESIDUAL_WAEVAL_TOTAL_LEMMA = prove
 (`!p s (r:A ring) (a:B ring) h (t:I->bool) e f g Delta y.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\ FINITE t /\
        ring_polynomial r f /\
        (!i. g i IN ring_carrier(abc_witt_w p s a)) /\
        Delta IN ring_carrier(abc_witt_w p s a) /\
        y IN ring_carrier(abc_witt_w p s a)
        ==> abc_witt_waeval (r,a) h (abc_residual_var_assign g Delta y)
              (abc_residual_formal p s r t e f) =
            abc_witt_waeval (r,a) h
              (abc_count_vec2
                 (ring_add (abc_witt_w p s a)
                    (ring_product (abc_witt_w p s a) t
                       (\i. ring_pow (abc_witt_w p s a) (g i) (e i)))
                    Delta)
                 y)
              f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k:(I)abc_residual_var.
      abc_residual_var_assign (g:I->num->B) Delta y k IN
      ring_carrier(abc_witt_w p s (a:B ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN
    ASM_REWRITE_TAC[abc_residual_var_assign];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = abc_witt_waeval (r:A ring,a:B ring) h
          (abc_residual_var_assign (g:I->num->B) Delta y)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (r:A ring) (:(I)abc_residual_var#num),a:B ring)
                     G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_WAEVAL; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[abc_residual_formal] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (ISPECL [`r:A ring`; `poly_ring (r:A ring) (:(I)abc_residual_var#num)`;
              `a:B ring`] ABC_WITT_ALG_HOM_WAEVAL) o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; abc_count_vec2] THEN
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC ABC_WITT_W_SLOT_IN_CARRIER THEN
    ASM_SMT_TAC[ABC_WITT_WX_IN_CARRIER; RING_ADD; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (abc_witt_w p s (poly_ring (r:A ring) (:(I)abc_residual_var#num)),
       abc_witt_w p s (a:B ring))
      (\x. (G:(((I)abc_residual_var#num->num)->A)->B) o x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_WITT_W_MAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (G:(((I)abc_residual_var#num->num)->A)->B) o abc_witt_wx r s k =
        abc_residual_var_assign (g:I->num->B) Delta y k`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "G" THEN ASM_SIMP_TAC[ABC_WITT_MAP_WAEVAL_WX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(G:(((I)abc_residual_var#num->num)->A)->B) o
    ring_add (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num)))
      (ring_product (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num))) t
         (\i. ring_pow
                (abc_witt_w p s (poly_ring r (:(I)abc_residual_var#num)))
                (abc_witt_wx r s (abc_residual_var_factor i)) ((e:I->num) i)))
      (abc_witt_wx r s abc_residual_var_inc) =
    ring_add (abc_witt_w p s (a:B ring))
      (ring_product (abc_witt_w p s a) t
         (\i. ring_pow (abc_witt_w p s a) ((g:I->num->B) i) (e i)))
      Delta`
  (ASSUME_TAC o REWRITE_RULE[FUN_EQ_THM; o_THM]) THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th); RING_PRODUCT;
       ABC_WITT_WX_IN_CARRIER;
      BETA_RULE(MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
        RING_HOMOMORPHISM_PRODUCT_POW) th);
      abc_residual_var_assign]);
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_waeval] THEN MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `(:num#num)` THEN
  ASM_REWRITE_TAC[IN_UNIV; GSYM RING_POLYNOMIAL; o_THM] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[ABC_WITT_WAEVAL_IN_CARRIER];
    ASM_SMT_TAC[ABC_WITT_WAEVAL_C];
    REWRITE_TAC[abc_count_vec2] THEN X_GEN_TAC `v:num#num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `SND(v:num#num)` o
      SPEC `abc_residual_var_other:(I)abc_residual_var`) THEN
    REWRITE_TAC[o_THM; abc_residual_var_assign]]);;

let ABC_RESIDUAL_WAEVAL_FORMAL = prove
 (`!p s (r:A ring) (a:B ring) h (t:I->bool) e f g Delta y.
        prime p /\ ~(p = 2) /\ ring_homomorphism(r,a) h /\ FINITE t /\
        ring_polynomial r f /\
        (!i. i IN t ==> g i IN ring_carrier(abc_witt_w p s a)) /\
        Delta IN ring_carrier(abc_witt_w p s a) /\
        y IN ring_carrier(abc_witt_w p s a)
        ==> abc_witt_waeval (r,a) h (abc_residual_var_assign g Delta y)
              (abc_residual_formal p s r t e f) =
            abc_witt_waeval (r,a) h
              (abc_count_vec2
                 (ring_add (abc_witt_w p s a)
                    (ring_product (abc_witt_w p s a) t
                       (\i. ring_pow (abc_witt_w p s a) (g i) (e i)))
                    Delta)
                 y)
              f`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `g' = \i:I. if i IN t then (g:I->num->B) i
               else ring_0(abc_witt_w p s (a:B ring))` THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `a:B ring`; `h:A->B`;
                 `t:I->bool`; `e:I->num`; `f:(num#num->num)->A`;
                 `g':I->num->B`; `Delta:num->B`; `y:num->B`]
                ABC_RESIDUAL_WAEVAL_TOTAL_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(a:B) = a' /\ (b:B) = b' ==> a' = b' ==> a = b`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_RESIDUAL_WAEVAL_RESTRICT_LEMMA THEN
    EXISTS_TAC `t:I->bool` THEN
    ASM_SMT_TAC[ABC_RESIDUAL_ST_LEMMA; ABC_WITT_W_SLOT_IN_CARRIER];
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_PRODUCT_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Substituting after extraction recovers the jets.                          *)
(* ------------------------------------------------------------------------- *)

let ABC_RESIDUAL_W_WP_LEMMA = prove
 (`!p s (r:A ring) (x:num->(V#num->num)->A).
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s (abc_witt_wp r s))
        ==> x IN ring_carrier(abc_witt_w p s (poly_ring r (:V#num)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(x:num->(V#num->num)->A) IN
    ring_carrier(abc_witt_w p s (abc_witt_wp (r:A ring) s))` THEN
  ASM_SIMP_TAC[ABC_WITT_W_CARRIER; abc_witt_wp; POLY_RING_CLAUSES; IN_ELIM_THM;
    SUBSET_UNIV]);;

let ABC_RESIDUAL_JET_SUBSTITUTE = prove
 (`!p s (r:A ring) (t:I->bool) e b f rho (z:V->num->A) g Delta y.
        prime p /\ ~(p = 2) /\ ~(s = 0) /\ FINITE t /\ ring_polynomial r f /\
        poly_mul r
          (ring_product (poly_ring r (:(I)abc_residual_var#num)) t
             (\i. poly_pow r (poly_var r (abc_residual_var_base i)) (b i)))
          (abc_residual_residual p s r t rho e b f) =
        abc_residual_kept p s r t rho e f /\
        (!i. z i IN ring_carrier(abc_witt_w p s r)) /\
        (!i. i IN t ==> g i IN ring_carrier(abc_witt_w p s (abc_witt_wp r s))) /\
        Delta IN ring_carrier(abc_witt_w p s (abc_witt_wp r s)) /\
        y IN ring_carrier(abc_witt_w p s (abc_witt_wp r s)) /\
        abc_witt_w_low p s r (abc_witt_wt p) (&1)
          (abc_witt_shift p s r z o Delta)
        ==> abc_witt_jet p s r z rho
              (abc_witt_waeval (r,poly_ring r (:V#num)) (poly_const r)
                 (abc_count_vec2
                    (ring_add (abc_witt_w p s (poly_ring r (:V#num)))
                       (ring_product (abc_witt_w p s (poly_ring r (:V#num))) t
                          (\i. ring_pow (abc_witt_w p s (poly_ring r (:V#num)))
                                 (g i) (e i)))
                       Delta)
                    y)
                 f)
              (poly_mul r
                 (ring_product (poly_ring r (:V#num)) t
                    (\i. poly_pow r (g i 0) (b i)))
                 (abc_witt_waeval (r,poly_ring r (:V#num)) (poly_const r)
                    (abc_residual_var_assign g Delta y)
                    (abc_residual_residual p s r t rho e b f)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. i IN t ==> (g:I->num->(V#num->num)->A) i IN
                    ring_carrier(abc_witt_w p s (poly_ring r (:V#num)))) /\
    (Delta:num->(V#num->num)->A) IN
    ring_carrier(abc_witt_w p s (poly_ring r (:V#num))) /\
    (y:num->(V#num->num)->A) IN
    ring_carrier(abc_witt_w p s (poly_ring r (:V#num)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_RESIDUAL_W_WP_LEMMA]; ALL_TAC] THEN
  ABBREV_TAC
   `g' = \i:I. if i IN t then (g:I->num->(V#num->num)->A) i
               else
               ring_0(abc_witt_w p s (poly_ring (r:A ring) (:V#num)))` THEN
  SUBGOAL_THEN
   `!i. (g':I->num->(V#num->num)->A) i IN
        ring_carrier(abc_witt_w p s (poly_ring (r:A ring) (:V#num)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:(I)abc_residual_var.
      abc_residual_var_assign (g':I->num->(V#num->num)->A) Delta y k IN
      ring_carrier(abc_witt_w p s (poly_ring (r:A ring) (:V#num)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN
    ASM_REWRITE_TAC[abc_residual_var_assign];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = abc_witt_waeval (r:A ring,poly_ring r (:V#num)) (poly_const r)
          (abc_residual_var_assign (g':I->num->(V#num->num)->A) Delta y)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring (r:A ring) (:(I)abc_residual_var#num),
                      poly_ring r (:V#num)) G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_WITT_RING_HOMOMORPHISM_WAEVAL; RING_HOMOMORPHISM_POLY_CONST;
     ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ABC_RESIDUAL_WAEVAL_FORMAL;
    RING_HOMOMORPHISM_POLY_CONST] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring r
               {v | !i. FST v = abc_residual_var_factor i ==> (i:I) IN t})
        ==> abc_witt_waeval (r,poly_ring r (:V#num)) (poly_const r)
              (abc_residual_var_assign (g:I->num->(V#num->num)->A) Delta y) q =
            (G:(((I)abc_residual_var#num->num)->A)->(V#num->num)->A) q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN
    MATCH_MP_TAC ABC_RESIDUAL_WAEVAL_RESTRICT_LEMMA THEN
    EXISTS_TAC `t:I->bool` THEN ASM_SMT_TAC[ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_RESIDUAL_ST_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!k j. (G:(((I)abc_residual_var#num->num)->A)->(V#num->num)->A)
            (poly_var r (k,j)) =
          abc_residual_var_assign (g':I->num->(V#num->num)->A) Delta y k j`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "G" THEN
    MATCH_MP_TAC ABC_WITT_WAEVAL_X THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_POLY_CONST; ABC_WITT_W_SLOT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[abc_witt_jet] THEN
  SUBGOAL_THEN
   `poly_sub r
      ((G:(((I)abc_residual_var#num->num)->A)->(V#num->num)->A)
         (abc_residual_formal p s r t e f))
      (poly_mul r
         (ring_product (poly_ring r (:V#num)) t
            (\i. poly_pow r ((g:I->num->(V#num->num)->A) i 0) ((b:I->num) i)))
         (G (abc_residual_residual p s r t rho e b f))) =
    G (poly_sub r (abc_residual_formal p s r t e f)
                  (abc_residual_kept p s (r:A ring) (t:I->bool) rho e f))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term
            ((=) `abc_residual_kept p s (r:A ring) (t:I->bool) rho e f`))
          (concl th))) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC(map (fun l ->
        REWRITE_RULE[GSYM POLY_CLAUSES; IN_ELIM_THM]
          (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] l) th))
       [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
         RING_HOMOMORPHISM_PRODUCT_POW] @
      [REWRITE_RULE[GSYM POLY_CLAUSES; IN_ELIM_THM]
         (ISPEC `poly_ring (r:A ring) (:(I)abc_residual_var#num)` RING_PRODUCT);
       POLY_RING_IMP_POLYNOMIAL; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR;
       abc_residual_var_base; abc_residual_var_assign])) THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN EXPAND_TAC "g'" THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r:A ring`;
    `\q. abc_witt_shift p s r (z:V->num->A)
           ((G:(((I)abc_residual_var#num->num)->A)->(V#num->num)->A) q)`;
    `abc_residual_inc_wt p:(I)abc_residual_var#num->real`;
    `abc_witt_wt p:V#num->real`; `rho:real`;
    `poly_sub r (abc_residual_formal p s r t e f)
                (abc_residual_kept p s (r:A ring) (t:I->bool) rho e f)`]
   ABC_WITT_HIGH_SUBST) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM o_DEF] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE;
     ABC_WITT_SHIFT_HOM_FULL];
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; POLY_RING_IMP_POLYNOMIAL];
    ASM_SIMP_TAC[ABC_RESIDUAL_HIGH_FORMAL_SUB_KEPT];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXPAND_TAC "G" THEN
    ASM_SMT_TAC[ABC_WITT_WAEVAL_C; RING_HOMOMORPHISM_POLY_CONST;
      ABC_WITT_SHIFT_C; ABC_WITT_LOW_C];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM] THEN
  MATCH_MP_TAC ABC_RESIDUAL_VAR_INDUCT THEN
  SIMP_TAC[abc_residual_inc_wt; abc_witt_scaled_wt; abc_residual_var_assign;
    REAL_MUL_LZERO; REAL_MUL_LID; ABC_WITT_LOW_ANY; abc_witt_wt; REAL_POW_LE;
    REAL_POS] THEN
  ASM_SMT_TAC[abc_witt_w_low; o_THM; ABC_WITT_W_SLOT_GE;
    NOT_LT; POLY_RING_CLAUSES; poly_0; ABC_WITT_SHIFT_C; RING_0;
      ABC_WITT_LOW_ZERO]);;
